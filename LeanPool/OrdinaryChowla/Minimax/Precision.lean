/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Track
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit integer tolerances for a product comparison -/

@[expose] public section
noncomputable section
open Real

namespace Chowla.Minimax

/-- The period, number of intervals, and Lipschitz bound required of the comparison. -/
def testSize (q L : ℝ) : ℕ := ⌈exp q + L + 3⌉₊

/-- Simultaneous inverse tolerance for a list of M source manifolds. -/
def tolerance (q κ : ℝ) (M : ℕ) : ℕ := ⌈40 * (1 + κ) * (M + 1) * exp q⌉₊

variable {q κ L : ℝ} {M : ℕ}

theorem testSize_bounds (q : ℝ) (hL : 0 ≤ L) :
    3 ≤ testSize q L ∧ exp q + L ≤ testSize q L ∧ (testSize q L : ℝ) ≤ exp q + L + 4 := by
  have hi : exp q + L + 3 ≤ (testSize q L : ℝ) := Nat.le_ceil _
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp q + L + 3)
  unfold testSize at *
  have h₃ : (3 : ℝ) ≤ ⌈exp q + L + 3⌉₊ := by linarith only [hi, hL, exp_pos q]
  exact ⟨by exact_mod_cast h₃, by linarith only [hi], by linarith only [hu]⟩

theorem sparseSize_exp (hq : 0 ≤ q) :
    (sparseSize (exp (-q)) : ℝ) ≤ 5 * exp (2 * q) := by
  have hs := sparseSize_upper (exp_pos (-q)) (exp_le_one_iff.mpr (by linarith))
  rw [exp_neg, inv_pow, div_inv_eq_mul, ← exp_natCast_mul, Nat.cast_ofNat] at hs
  rwa [exp_neg]

theorem tolerance_pos (q : ℝ) (hκ : 0 < κ) (M : ℕ) : 0 < tolerance q κ M :=
  Nat.ceil_pos.mpr (by positivity)

theorem tolerance_error (q : ℝ) (hκ : 0 < κ) (M : ℕ) :
    (1 : ℝ) / tolerance q κ M ≤ exp (-q) / 20 ∧
      (1 : ℝ) / tolerance q κ M ≤ exp (-q) / (40 * κ) / (M + 1) := by
  have hT : 0 < (tolerance q κ M : ℝ) := Nat.cast_pos.mpr (tolerance_pos q hκ M)
  have hi : 40 * (1 + κ) * (M + 1) * exp q ≤ (tolerance q κ M : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hκ.le) hm
  have hy := mul_le_mul_of_nonneg_right hx (exp_pos q).le
  have hz := mul_le_mul_of_nonneg_right hm (exp_pos q).le
  rw [exp_neg]
  constructor
  · field_simp
    linarith only [hi, hy, exp_pos q]
  · field_simp
    linarith only [hi, hz, exp_pos q]

theorem tolerance_large (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2 * q)) M : ℝ) ≤ (80 * ((M : ℝ) + 1) + 1) * exp (3 * q) := by
  have hu := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 40 * (1 + exp (2 * q)) * (M + 1) * exp q)
  have hh : exp q ≤ exp (3 * q) := exp_le_exp.mpr (by linarith)
  have h₁ : 1 ≤ exp (3 * q) := one_le_exp_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ M + 1)
  have he : exp (2 * q) * exp q = exp (3 * q) := by rw [← exp_add]; congr 1; ring
  have he' : (M + 1 : ℝ) * (exp (2 * q) * exp q) = (M + 1 : ℝ) * exp (3 * q) :=
    congrArg (fun z => (M + 1 : ℝ) * z) he
  unfold tolerance
  linarith only [hu, h₁, hm, he']

/-- It suffices to establish the single inverse tolerance in both slots. -/
theorem comparison_of_uniform {A B : Track} {S : Finset ℕ} {N : ℕ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (h : ∀ g : A.G, ((A.product B).problem A.L g N (testSize q L)).Holds S N
      (1 / (tolerance q κ M : ℝ)) (1 / (tolerance q κ M : ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q) / 20) (exp (-q) / (40 * κ) / (M + 1)) := by
  intro g
  obtain ⟨h₁, h₂, _⟩ := testSize_bounds q hL
  obtain ⟨he, hd⟩ := tolerance_error q hκ M
  exact ⟨_, h₁, h₂, (h g).mono he hd⟩

theorem comparison_reduce {A B : Track} {S : Finset ℕ} {N : ℕ} {r : ℝ}
    (hκ : 0 < κ) (hqr : q ≤ r)
    (h : A.Comparison B S N (exp r) L
      (1 / (tolerance q κ M : ℝ)) (1 / (tolerance q κ M : ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q) / 20) (exp (-q) / (40 * κ) / (M + 1)) := by
  intro g
  obtain ⟨Q, hQ, hKL, hc⟩ := h g
  obtain ⟨he, hd⟩ := tolerance_error q hκ M
  exact ⟨Q, hQ, (add_le_add (exp_le_exp.mpr hqr) le_rfl).trans hKL, hc.mono he hd⟩

theorem tolerance_exp (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2 * q)) M : ℝ) ≤ exp (80 * ((M : ℝ) + 1) + 1 + 3 * q) := by
  rw [exp_add]
  exact (tolerance_large hq M).trans
    (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (exp_pos _).le)

theorem enlarge_size {r : ℝ} {d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    r ≤ exp ((r + d) ^ d) := by
  have hh : 1 ≤ r + d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans
    (le_self_pow₀ hh (by omega))).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))

end Chowla.Minimax
