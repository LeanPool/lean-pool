/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Period -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ}

lemma w_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q)
    {x y : ℕ} (h : x ≡ y [MOD (2 * Q).factorial]) : w A x = w A y := by
  rw [w_nat, w_nat]
  refine sum_congr rfl fun d hd => ?_
  simp only [h.dvd_iff (Nat.dvd_factorial (hQ.trans_le (hA d hd).1) (hA d hd).2.le)]

lemma W_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (U V : ℝ)
    {x y : ℕ} (h : x ≡ y [MOD (2 * Q).factorial]) : W A U V x = W A U V y := by
  simp only [W, w_modEq hQ hA h]

lemma w_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q)
    {d : ℕ} (hd : d.Coprime (2 * Q).factorial) (x : ℕ) :
    w A (↑(d * x)) = w A x := by
  rw [w_nat, w_nat]
  refine sum_congr rfl fun a ha => ?_
  have h := (hd.of_dvd_right
    (Nat.dvd_factorial (hQ.trans_le (hA a ha).1) (hA a ha).2.le)).symm
  have he : a ∣ d * x ↔ a ∣ x :=
    ⟨fun hax => h.dvd_of_dvd_mul_left hax, fun hax => dvd_mul_of_dvd_right hax _⟩
  simp only [he]

lemma W_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (U V : ℝ)
    {d : ℕ} (hd : d.Coprime (2 * Q).factorial) (x : ℕ) :
    W A U V (↑(d * x)) = W A U V x := by
  simp only [W, w_coprime hQ hA hd]

lemma I_period_mul (u : Cut) (b : ℕ) {M : ℕ} (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x + M) = f x) :
    (M : ℝ) * I u b (fun _ n => f n) = b * ∑ i ∈ range M, f i := by
  have h (n : ℕ) : ∑ i ∈ range M, f (n + i) = ∑ i ∈ range M, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := sum_range_succ' (fun i => f (n + i)) M
      rw [sum_range_succ, hper, Nat.add_zero] at e
      rw [← ih]
      simp only [Nat.succ_add, Nat.add_succ] at e ⊢
      exact (add_right_cancel e).symm
  let F (i : ℕ) : Obs := fun _ n => f (n + i)
  have hb (i : ℕ) : Bdd (F i) := by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun X n => hC X _⟩
  calc
    _ = ∑ i ∈ range M, I u b (F i) := by
      simp only [F, I_shift u b hf, sum_const, card_range, nsmul_eq_mul]
    _ = I u b (fun _ n => ∑ i ∈ range M, f (n + i)) :=
      (I_sum u b _ F (fun i _ => hb i)).symm
    _ = _ := by simp only [h, I_const]

lemma I_period_scale (u : Cut) (b k : ℕ) {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x + M) = f x) :
    I u (k * b) (fun _ n => f n) = k * I u b (fun _ n => f n) := by
  apply mul_left_cancel₀ (by positivity : (M : ℝ) ≠ 0)
  rw [I_period_mul u _ _ hf hper, mul_left_comm (M : ℝ), I_period_mul u _ _ hf hper,
    Nat.cast_mul, mul_assoc]

end Chowla.Divisors
