/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost class used in the finite descent

The input dimension is at most p. The input heights and coefficient
bounds are at most exp p. Every cost below is at most exp of a fixed
polynomial in p, uniformly over all these inputs. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 Polynomial

namespace Chowla.Transport

/-- Single real parameter absorbing dimension and logarithmic height bounds. -/
def parameter (d H D : ℕ) : ℝ :=
  (d : ℝ) + 1 + Real.log ((H : ℝ) + 1) + (Real.log ((D : ℝ) + 1) + Real.log ((D : ℝ) + 1))

/-- Monotone size allowance for the two product estimates. -/
def productCap (C K d H D : ℕ) :=
  max D (max ⌈Real.exp ((parameter d H D + C) ^ C)⌉₊
    ⌈Real.exp ((parameter d H D + K) ^ K)⌉₊)

lemma parameter_bounds (d H D : ℕ) :
    1 ≤ parameter d H D ∧ (d : ℝ) ≤ parameter d H D ∧
    (H : ℝ) ≤ Real.exp (parameter d H D) ∧
    (D : ℝ) ^ 2 ≤ Real.exp (parameter d H D) ∧
    (D : ℝ) ≤ Real.exp (parameter d H D) := by
  have hh := Real.log_nonneg (show 1 ≤ (H : ℝ) + 1 by simp)
  have hd := Real.log_nonneg (show 1 ≤ (D : ℝ) + 1 by simp)
  have h₁ : Real.log ((H : ℝ) + 1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₂ : Real.log ((D : ℝ) + 1) + Real.log ((D : ℝ) + 1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₃ := Real.exp_le_exp.mpr h₁
  have h₄ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log (by positivity)] at h₃
  rw [Real.exp_add, Real.exp_log (by positivity)] at h₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  · unfold parameter; linarith
  · linarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]

/-- Dimension and height data controlled by one nonnegative real parameter. -/
structure Data where
  /-- Dimension parameter in the growth estimates. -/
  d : ℕ
  /-- Height allowance for the structural data. -/
  H : ℕ
  /-- Initial size bound on the factors. -/
  D : ℕ
  /-- Common parameter dominating the dimension and logarithmic sizes. -/
  p : ℝ
  hp : 0 ≤ p
  hd : (d : ℝ) ≤ p
  hh : (H : ℝ) ≤ Real.exp p
  hb : (D : ℝ) ≤ Real.exp p

/-- Growth bounded by the exponential of a polynomial in the common parameter. -/
def Cost (f : Data → ℕ) :=
  ∃ R : Polynomial ℕ, ∀ u : Data, (f u : ℝ) ≤ Real.exp (R.eval₂ (Nat.castRingHom ℝ) u.p)

namespace Cost
variable {f g : Data → ℕ}

theorem bound (h : Cost f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : Data, (f u : ℝ) ≤ Real.exp ((u.p + C) ^ C) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget R
  exact ⟨C, hC, fun u => (hR u).trans (Real.exp_le_exp.mpr (h u.p u.hp))⟩

lemma down (hg : Cost g) (h : ∀ u, f u ≤ g u) : Cost f := by
  obtain ⟨R, hR⟩ := hg
  exact ⟨R, fun u => (Nat.cast_le.mpr (h u)).trans (hR u)⟩

private lemma le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma const (a : ℕ) : Cost (fun _ => a) := by
  refine ⟨C a, fun u => ?_⟩
  simpa using (le_exp (a : ℝ))

lemma dim : Cost Data.d := by
  refine ⟨X, fun u => ?_⟩
  simpa using u.hd.trans (le_exp u.p)

lemma height : Cost Data.H := ⟨X, fun u => by simpa using u.hh⟩
lemma input : Cost Data.D := ⟨X, fun u => by simpa using u.hb⟩

lemma mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨S, hS⟩ := hg
  refine ⟨R + S, fun u => ?_⟩
  rw [Nat.cast_mul, eval₂_add, Real.exp_add]
  exact mul_le_mul (hR u) (hS u) (Nat.cast_nonneg _) (Real.exp_pos _).le

private lemma add_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp x + Real.exp y ≤ Real.exp (x + y + 1) := by
  have h₁ := Real.exp_le_exp.mpr (show x ≤ x + y by linarith)
  have h₂ := Real.exp_le_exp.mpr (show y ≤ x + y by linarith)
  rw [Real.exp_add (x + y)]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (x + y)]

lemma add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨S, hS⟩ := hg
  refine ⟨R + S + 1, fun u => ?_⟩
  rw [Nat.cast_add, eval₂_add, eval₂_add, eval₂_one]
  exact (add_le_add (hR u) (hS u)).trans
    (add_exp (natPolynomial_eval_nonneg R u.hp) (natPolynomial_eval_nonneg S u.hp))

lemma sup (hf : Cost f) (hg : Cost g) : Cost (fun u => max (f u) (g u)) :=
  (hf.add hg).down (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

lemma pow (hf : Cost f) (n : ℕ) : Cost (fun u => f u ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma dim_pow (hf : Cost f) : Cost (fun u => f u ^ u.d) := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨X * R, fun u => ?_⟩
  rw [Nat.cast_pow, eval₂_mul, eval₂_X]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR u) _).trans
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u.hd
    (natPolynomial_eval_nonneg R u.hp))

private lemma rounded (a : ℕ) (hf : Cost f) :
    Cost (fun u => ⌈Real.exp ((parameter u.d u.H (f u) + a) ^ a)⌉₊) := by
  obtain ⟨R, hR⟩ := height.add (const 1)
  obtain ⟨S, hS⟩ := hf.add (const 1)
  let Q : Polynomial ℕ := (X + 1 + R + (S + S) + C a) ^ a
  refine ⟨Q + 0 + 1, fun u => ?_⟩
  have hh := Real.log_le_log (by positivity) (hR u)
  have hd := Real.log_le_log (by positivity) (hS u)
  rw [Real.log_exp, Nat.cast_add, Nat.cast_one] at hh hd
  have hq : (parameter u.d u.H (f u) + a) ^ a ≤ Q.eval₂ (Nat.castRingHom ℝ) u.p := by
    simp only [Q, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_one, Nat.coe_castRingHom]
    apply pow_le_pow_left₀ (add_nonneg (zero_le_one.trans (parameter_bounds _ _ _).1)
      (Nat.cast_nonneg _))
    unfold parameter
    exact add_le_add (add_le_add (add_le_add (add_le_add u.hd le_rfl) hh)
      (add_le_add hd hd)) le_rfl
  rw [eval₂_add, eval₂_add, eval₂_zero, eval₂_one]
  apply (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
  exact (add_le_add (Real.exp_le_exp.mpr hq) (Real.exp_zero.ge)).trans
    (add_exp (natPolynomial_eval_nonneg Q u.hp) le_rfl)

lemma product (C K : ℕ) (hf : Cost f) :
    Cost (fun u => productCap C K u.d u.H (f u)) :=
  hf.sup ((rounded C hf).sup (rounded K hf))

end Cost
end Chowla.Transport
