/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Simultaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact denominator arithmetic for affine pullback

A coordinate integral after multiplication by pʲ is already integral
if its small rational approximation can be cleared by a denominator
strictly less than p. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

/-- The real number is the cast of an integer. -/
def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

/-- Multiplication by `q` makes every coordinate integral. -/
def OnGrid {ι : Type*} (q : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, Whole ((q : ℝ) * x i)

namespace Whole

variable {x y : ℝ}

protected lemma zero : Whole 0 := ⟨0, Int.cast_zero⟩
lemma of_int (m : ℤ) : Whole (m : ℝ) := ⟨m, rfl⟩
lemma of_nat (m : ℕ) : Whole (m : ℝ) := ⟨m, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; rfl⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by push_cast; rfl⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by push_cast; rfl⟩

lemma pow (hx : Whole x) (k : ℕ) : Whole (x ^ k) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ k, by push_cast; rfl⟩

lemma sum {ι : Type*} {f : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, Whole (f i)) :
    Whole (∑ i ∈ S, f i) := by
  classical
  choose! a ha using h
  exact ⟨∑ i ∈ S, a i, by rw [Int.cast_sum]; exact sum_congr rfl ha⟩

lemma eq_zero (hx : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have ha : |a| < 1 := by exact_mod_cast hs
  rw [abs_lt] at ha
  have : a = 0 := by omega
  simp [this]

lemma coprime {m n : ℕ} (hm : Whole (m * x)) (hn : Whole (n * x)) (hc : m.Coprime n) :
    Whole x := by
  obtain ⟨a, b, h⟩ := hc.isCoprime
  have he : (a : ℝ) * m + (b : ℝ) * n = 1 := by exact_mod_cast h
  have hs := ((of_int a).mul hm).add ((of_int b).mul hn)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, he, one_mul] at hs

/-- No denominators depending on the inverse theorem survive this step. -/
theorem remove_prime {p j b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p)
    (hx : Whole ((p : ℝ) ^ j * x)) (a : ℤ)
    (hs : |(p : ℝ) ^ j * (b * x - a)| < 1) : Whole x := by
  have hi : Whole ((p : ℝ) ^ j * (b * x - a)) := by
    rw [mul_sub, mul_left_comm _ (b : ℝ)]
    exact ((of_nat b).mul hx).sub (((of_nat p).pow j).mul (of_int a))
  have he := (mul_eq_zero.mp (hi.eq_zero hs)).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hb' : Whole (b * x) := ⟨a, (sub_eq_zero.mp he).symm⟩
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun hd => hbp.not_ge
    (Nat.le_of_dvd hb hd))
  apply coprime (m := p ^ j) _ hb' (hcop.pow_left j)
  rwa [Nat.cast_pow]

end Whole

end Chowla.Transport
