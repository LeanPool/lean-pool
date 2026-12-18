/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Polynomial
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

/-! # Scalar polynomial tests on a block

The cutoff, period, and polynomial are attached to a single vertex.
The restriction to two dilates at any pair of offsets is again one
interval test with a product period.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub norm_ePhase)

/-- Every integer in a finite interval satisfying an order-convex
predicate belongs to one contiguous portion of the interval. -/
theorem clip (M : ℕ) (F : ℕ → Prop)
    (hc : ∀ x y z : ℕ, x ≤ y → y ≤ z → F x → F z → F y) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ M ∧ ∀ n : ℕ, n ∈ Ico l r ↔ n < M ∧ F n := by
  classical
  let S := (range M).filter F
  have he (n) : n ∈ S ↔ n < M ∧ F n := by simp [S]
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let u := S.max' hn
    have hl := S.min'_mem hn
    have hu := S.max'_mem hn
    have hle : l ≤ u := min'_le _ _ hu
    have hum : u < M := ((he _).mp hu).1
    refine ⟨l, u + 1, by omega, by omega, ?_⟩
    intro n
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp h
      exact ⟨by omega, hc l n u h₁ (by omega) ((he _).mp hl).2 ((he _).mp hu).2⟩
    · intro h
      have hh := (he _).mpr h
      exact mem_Ico.mpr ⟨min'_le _ _ hh, Nat.lt_succ_of_le (le_max' _ _ hh)⟩
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, fun n => ?_⟩
    rw [← he, not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The affine restriction of a periodic word has the same period. -/
theorem periodic_affine {ψ : ℕ → ℂ} {d : ℕ} (hp : Function.Periodic ψ d) (a q : ℕ) :
    Function.Periodic (fun n => ψ (a + q * n)) d := by
  intro n
  change ψ (a + q * (n + d)) = _
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact hp.nsmul q (a + q * n)

theorem periodic_multiple {ψ : ℕ → ℂ} {d m : ℕ} (hp : Function.Periodic ψ d)
    (hd : d ∣ m) : Function.Periodic ψ m := by
  obtain ⟨n, rfl⟩ := hd
  rw [Nat.mul_comm]
  exact hp.nsmul n

theorem degree_affine {k : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ k) (q a : ℝ) :
    (P.comp (C q * X + C a)).natDegree ≤ k := by
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_comp, natDegree_linear hq, mul_one]
  exact hp

/-- A scalar polynomial phase times a bounded periodic weight on an
arbitrary subinterval of the selected block. -/
structure Test (k h z : ℕ) (B : ℝ) (P : ℝ[X]) (f : ℕ → ℂ) : Prop where
  degree : P.natDegree ≤ k
  data : ∃ l r d : ℕ, z ≤ l ∧ l ≤ r ∧ r ≤ z + h ∧ 0 < d ∧ (d : ℝ) ≤ B ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * ePhase (P.eval n) else 0

namespace Test

variable {k h z w : ℕ} {B : ℝ} {P R : ℝ[X]} {f g : ℕ → ℂ}

theorem mono (hf : Test k h z B P f) {B' : ℝ} (hB : B ≤ B') :
    Test k h z B' P f := by
  obtain ⟨l, r, d, hl, hr, ht, hd, hb, he⟩ := hf.data
  exact ⟨hf.degree, l, r, d, hl, hr, ht, hd, hb.trans hB, he⟩

theorem product (hf : Test k h z B P f) (hg : Test k h w B R g) (M a b p q : ℕ) :
    Test k M 0 (B ^ 2) (P.comp (C (q : ℝ) * X + C (a : ℝ)) -
      R.comp (C (p : ℝ) * X + C (b : ℝ)))
      (fun n => if n < M then f (a + q * n) * conj (g (b + p * n)) else 0) := by
  obtain ⟨l, r, d, _, _, _, hd, hB, ψ, hper, hunit, he⟩ := hf.data
  obtain ⟨l', r', d', _, _, _, hd', hB', φ, hper', hunit', he'⟩ := hg.data
  let F (n : ℕ) := a + q * n ∈ Ico l r ∧ b + p * n ∈ Ico l' r'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F, mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := clip M F hc
  refine ⟨(natDegree_sub_le _ _).trans (max_le (degree_affine hf.degree _ _)
    (degree_affine hg.degree _ _)), u, v, d * d', Nat.zero_le _, hu, by omega,
    Nat.mul_pos hd hd', ?_, fun n => ψ (a + q * n) * conj (φ (b + p * n)), ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, sq]
    exact mul_le_mul hB hB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hB)
  · have h₁ := periodic_multiple (periodic_affine hper a q) (dvd_mul_right d d')
    have h₂ := periodic_multiple (periodic_affine hper' b p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · intro n
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · intro n
    rw [he, he']
    simp only [huv]
    by_cases hn : n < M
    · by_cases h₁ : a + q * n ∈ Ico l r
      · by_cases h₂ : b + p * n ∈ Ico l' r'
        · simp only [F, hn, h₁, h₂, and_self, ite_true, eval_sub, eval_comp, eval_add,
            eval_mul, eval_C, eval_X, ePhase_sub, map_mul, Nat.cast_add, Nat.cast_mul,
            starRingEnd_apply]
          rw [add_comm (a : ℝ), add_comm (b : ℝ)]
          ring
        · simp only [F, hn, h₂, and_false, ite_false, ite_true, map_zero, mul_zero]
      · simp only [F, hn, h₁, false_and, and_false, ite_false, ite_true, zero_mul]
    · simp [hn]

end Test
end Chowla.Abelian
