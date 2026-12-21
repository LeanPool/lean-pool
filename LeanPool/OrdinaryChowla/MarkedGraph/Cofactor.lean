/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Divisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Extracting one prime and applying Cauchy–Schwarz on the cofactor -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q η : ℝ} {X h j : ℕ} {A : ℕ → ℂ}

/-- Marked correlation summed over the full working interval. -/
def total (P U : Finset ℕ) (j X : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico 1 (3 * X), (F P (mark U) j n : ℂ) * A n

/-- Sum of the word over all outer prime multiples of a cofactor. -/
def comb (U : Finset ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ := ∑ q ∈ U, A (q * m)

/-- Weighted second moment of the sums over outer prime multiples. -/
def energy (M : ℕ) (w : ℕ → ℝ) (U : Finset ℕ) (A : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Ico 1 M, w m * ‖comb U A m‖^2

theorem dilate_sum {B M q : ℕ} (hq : 0 < q) (hb : B ≤ q * M)
    (f : ℕ → ℂ) (hf : ∀ n, B ≤ n → f n = 0) :
    (∑ n ∈ Ico 1 B, if q ∣ n then f n else 0) = ∑ m ∈ Ico 1 M, f (q * m) := by
  calc
    _ = ∑ n ∈ Ico 1 (q * M), if q ∣ n then f n else 0 := by
      apply sum_subset (Ico_subset_Ico le_rfl hb)
      intro n hn hn'
      have h₁ := (mem_Ico.mp hn).1
      have h₂ : B ≤ n := le_of_not_gt (fun h => hn' (mem_Ico.mpr ⟨h₁, h⟩))
      simp [hf n h₂]
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun n _ => n / q) (fun m _ => q * m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn, hd⟩ := mem_filter.mp hn
        obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hq,
          (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])⟩
      · intro m hm
        obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hq h₁,
          Nat.mul_lt_mul_of_pos_left h₂ hq⟩, dvd_mul_right _ _⟩
      · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun m _ => Nat.mul_div_cancel_left _ hq
      · intro n hn
        rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem marked_eq (g : Primes P U Q) (n j : ℕ) :
    (mass U : ℂ) * F P (mark U) j n =
      ∑ q ∈ U, if q ∣ n then (L n : ℂ) * (ν P j n : ℂ) else 0 := by
  have hm : mass U * mark U n = ∑ q ∈ U, if q ∣ n then (1 : ℝ) else 0 := by
    rw [mark, ← mul_assoc, mul_inv_cancel₀ g.mass_pos.ne', one_mul]
  rw [F, ← Complex.ofReal_mul]
  rw [show mass U * (L n * mark U n * ν P j n) =
    mass U * mark U n * (L n * ν P j n) by ring, hm]
  simp only [sum_mul, ite_mul, one_mul, zero_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite Complex.ofReal, Complex.ofReal_zero]

theorem cofactor (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3 * X ≤ n → A n = 0) :
    (mass U : ℂ) * total P U j X A =
      ∑ m ∈ Ico 1 (length X Q), (-(L m : ℂ)) * ν P j m * comb U A m := by
  have hq (q : ℕ) (hq : q ∈ U) : 3 * X ≤ q * length X Q := by
    exact_mod_cast a.length_lo.trans
      (mul_le_mul_of_nonneg_right (g.band q hq).1 (by positivity))
  unfold total
  simp only [mul_sum, ← mul_assoc, marked_eq g, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  unfold comb
  simp only [mul_sum]
  rw [sum_comm (s := Ico 1 (length X Q))]
  apply sum_congr rfl
  intro q hmem
  rw [dilate_sum (g.outer q hmem).pos (hq q hmem) _
    (fun n hn => by simp [hs n hn])]
  exact sum_congr rfl fun m _ => by
    rw [L_mul_prime (g.outer _ hmem), g.nu_mul hmem, Complex.ofReal_neg]

theorem cofactor_cs (hp : ∀ p ∈ P, Nat.Prime p) (U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    ‖∑ m ∈ Ico 1 M, (-(L m : ℂ)) * ν P j m * comb U A m‖^2 ≤
      (M : ℝ) * energy M (ν P j) U A := by
  let f (m : ℕ) := (-(L m : ℂ)) * ν P j m * comb U A m
  have he (m : ℕ) (hm : m ∈ Ico 1 M) :
      ‖f m‖^2 ≤ ν P j m * (ν P j m * ‖comb U A m‖^2) := by
    unfold f
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Law.abs_L_eq (mem_Ico.mp hm).1, one_mul, Complex.norm_of_nonneg (nu_nonneg ..)]
    exact le_of_eq (by ring)
  have hn (m : ℕ) (_hm : m ∈ Ico 1 M) : 0 ≤ ν P j m * ‖comb U A m‖^2 :=
    mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => nu_nonneg P j m) hn he).trans
      (mul_le_mul_of_nonneg_right (nu_sum_le hp j M) (sum_nonneg hn)))

/-- Normalization with no implicit constants. -/
theorem energy_lower (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3 * X ≤ n → A n = 0) (hη : 0 < η)
    (hb : η * X ≤ ‖total P U j X A‖) :
    η ^ 2 * X * (U.card : ℝ) ^ 2 ≤ 16 * Q * energy (length X Q) (ν P j) U A := by
  let E := energy (length X Q) (ν P j) U A
  have he : 0 ≤ E :=
    sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  have hQ := a.qpos
  have hX : 0 < (X : ℝ) := Nat.cast_pos.mpr a.xpos
  have h₁ : η * X * U.card ≤ 2 * Q * (mass U * ‖total P U j X A‖) := by
    linarith only [mul_le_mul hb (g.mass_lo hQ) (by positivity) (norm_nonneg _)]
  have h₂ : (mass U * ‖total P U j X A‖) ^ 2 ≤ length X Q * E := by
    rw [← Complex.norm_of_nonneg g.mass_pos.le, ← norm_mul, cofactor a g hs]
    exact cofactor_cs g.inner U j _ A
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2 * Q) ^ 2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right a.length_hi (mul_nonneg hQ.le he)
  change _ ≤ 16 * Q * E
  apply le_of_mul_le_mul_left _ hX
  linarith only [h₃, h₄, h₅]

end Chowla.MarkedGraph
