/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Prime
public import LeanPool.OrdinaryChowla.Minimax.Residues
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime Parseval with the actual line lengths -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

variable {p P N : ℕ}

@[simp] theorem norm_root (p a : ℕ) : ‖root p a‖ = 1 := norm_e _

private theorem primitive (hp : 0 < p) : IsPrimitiveRoot (root p 1) p := by
  have he : root p 1 = Complex.exp (2 * Real.pi * Complex.I / p) := by
    unfold root e
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp _ hp.ne'

private theorem root_pow (p a : ℕ) : root p a = (root p 1) ^ a := by
  unfold root e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem root_period (hp : 0 < p) (a : ℕ) : (root p a) ^ p = 1 := by
  rw [root_pow, ← pow_mul, mul_comm, pow_mul, (primitive hp).pow_eq_one, one_pow]

private theorem root_conj (p a b : ℕ) :
    (root p a) ^ b * conj ((root p a) ^ b) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_root, one_pow, one_pow,
    Complex.ofReal_one]

private theorem orthogonal (hp : 0 < p) (b c : Fin p) :
    (∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ c.val)) =
      if b = c then (p : ℂ) else 0 := by
  by_cases h : b = c
  · subst c
    simp only [root_conj, sum_const, card_range, nsmul_eq_mul, mul_one, ite_true]
  let r := root p 1
  let w := r ^ b.val * conj (r ^ c.val)
  have hw : w ≠ 1 := by
    intro he
    have hc : conj (r ^ c.val) * r ^ c.val = 1 := (mul_comm _ _).trans (root_conj p 1 c.val)
    have hb : r ^ b.val = r ^ c.val := by
      calc
        _ = w * r ^ c.val := by unfold w; rw [mul_assoc, hc, mul_one]
        _ = _ := by rw [he, one_mul]
    exact h (Fin.ext ((primitive hp).pow_inj b.isLt c.isLt hb))
  have hw' : w ^ p = 1 := by
    unfold w r
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm b.val, mul_comm c.val, pow_mul,
      pow_mul, root_period hp, one_pow, one_pow, map_one, one_mul]
  have hg : (∑ a ∈ range p, w ^ a) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hw)
    rw [geom_sum_mul, hw', sub_self, zero_mul]
  rw [ite_eq_right h, ← hg]
  refine sum_congr rfl fun a _ => ?_
  unfold w r
  rw [root_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm a b.val, mul_comm a c.val]

private theorem parseval_finite (hp : 0 < p) (c : Fin p → ℝ) :
    (∑ a ∈ range p, ‖∑ b, (c b : ℂ) * root p a ^ b.val‖^2) =
      (p : ℝ) * ∑ b, (c b) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  have he (b d : Fin p) :
      (∑ a ∈ range p, (c b : ℂ) * root p a ^ b.val *
        ((c d : ℂ) * conj (root p a ^ d.val))) =
      if b = d then (p : ℂ) * (c b : ℂ) ^ 2 else 0 := by
    calc
      _ = (c b : ℂ) * c d * ∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ d.val) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [orthogonal hp]
        split
        next h => subst d; ring
        next => rw [mul_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [he, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

private theorem sum_residues_complex (hp : 0 < p) (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range N, f n = ∑ b : Fin p, ∑ i ∈ range (length N b), f (b.val + p * i) := by
  apply Complex.ext
  · simpa only [Complex.re_sum] using sum_residues hp N (fun n => (f n).re)
  · simpa only [Complex.im_sum] using sum_residues hp N (fun n => (f n).im)

theorem parseval_lines (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range p, ‖∑ n ∈ range N, (f n : ℂ) * root p a ^ n‖^2) =
      (p : ℝ) * ∑ b : Fin p, (∑ i ∈ range (length N b), f (b.val + p * i)) ^ 2 := by
  rw [← parseval_finite hp (fun b => ∑ i ∈ range (length N b), f (b.val + p * i))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_residues_complex hp]
  simp only [pow_add, pow_mul, root_period hp, one_pow, mul_one, Complex.ofReal_sum, sum_mul]

/-- Difference between the normalized line mean and the full mean. -/
def error (N : ℕ) (f : ℕ → ℝ) (b : Fin p) : ℝ :=
  (𝔼 i ∈ range (length N b), f (b.val + p * i)) - (𝔼 n ∈ range N, f n)

private def centered (N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - (𝔼 m ∈ range N, f m)

private theorem centered_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n) = 0 := by
  simp only [centered, sum_sub_distrib, sum_const, card_smul_expect, sub_self]

private theorem centered_sq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n ^ 2) ≤ ∑ n ∈ range N, f n ^ 2 := by
  let A := 𝔼 n ∈ range N, f n
  have he : (∑ n ∈ range N, f n) = N * A := by
    rw [← card_mul_expect, card_range]
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [he]
  change _ - 2 * (N * A) * A + N * A ^ 2 ≤ _
  linarith only [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg A)]

private theorem line_lower (hpN : p ≤ N) (b : Fin p) :
    N ≤ 2 * p * length N b := by
  have h := length_pos hpN b
  have hl : N ≤ b.val + p * length N b := not_lt.mp (fun h => (lt_irrefl _ (lt_length.mpr h)))
  have h' := Nat.le_mul_of_pos_right p h
  rw [mul_assoc]
  omega

private theorem line_scaled (hpN : p ≤ N) (f : ℕ → ℝ) (b : Fin p) :
    (N : ℝ) ^ 2 * error N f b ^ 2 ≤
      (2 * (p : ℝ)) ^ 2 * (∑ i ∈ range (length N b), centered N f (b.val + p * i)) ^ 2 := by
  have he : (∑ i ∈ range (length N b), centered N f (b.val + p * i)) =
      length N b * error N f b := by
    have hc := card_mul_expect (range (length N b)) (fun i => f (b.val + p * i))
    rw [card_range] at hc
    rw [error, mul_sub, hc]
    simp only [centered, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
  rw [he, mul_pow (length N b : ℝ) (error N f b), ← mul_assoc,
    ← mul_pow (2 * (p : ℝ)) (length N b : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast line_lower hpN b) _) (sq_nonneg _)

private theorem line_sum (hp : 0 < p) (hpN : p ≤ N) (f : ℕ → ℝ) :
    (N : ℝ) ^ 2 * ((∑ b : Fin p, error N f b ^ 2) / p) ≤
      4 * ∑ a ∈ (range p).erase 0,
        ‖∑ n ∈ range N, (centered N f n : ℂ) * root p a ^ n‖^2 := by
  have h₀ : (∑ n ∈ range N, (centered N f n : ℂ) * root p 0 ^ n) = 0 := by
    have hr : root p 0 = 1 := (root_pow p 0).trans (pow_zero _)
    simp only [hr, one_pow, mul_one, ← Complex.ofReal_sum, centered_sum, Complex.ofReal_zero]
  rw [sum_erase_eq_sub (mem_range.mpr hp), h₀, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, parseval_lines hp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h := sum_le_sum (s := univ) (fun b _ => line_scaled hpN f b)
  rw [← mul_sum, ← mul_sum] at h
  exact h.trans_eq (by ring)

/-- A uniform large sieve estimate for normalized prime trajectories.
There is no rounding error from replacing the length by N/p. -/
theorem line_sieve (hN : 0 < N) (hPN : 2 * P ≤ N) (f : ℕ → ℝ) :
    (N : ℝ) ^ 2 * ∑ p : primes P, ((∑ b : Fin p.val, error N f b ^ 2) / p.val) ≤
      (128 * (N : ℝ) + 256 * (P : ℝ) ^ 2) * ∑ n ∈ range N, f n ^ 2 := by
  have h (p : primes P) := line_sum (mem_primes.mp p.property).2.pos
    ((mem_primes.mp p.property).1.2.le.trans hPN) f
  rw [mul_sum]
  apply (sum_le_sum fun p _ => h p).trans
  rw [← mul_sum]
  have hs := prime_sieve P hN (fun n => (centered N f n : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans
  rw [← mul_assoc, show 4 * (32 * (N : ℝ) + 64 * (P : ℝ) ^ 2) =
    (128 * (N : ℝ) + 256 * (P : ℝ) ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (centered_sq N f) (by positivity)

end Chowla.LocalSieve
