/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Norm

/-! # Harmonic moments of two disjoint fixed marks -/

@[expose] public section
noncomputable section

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Weighted mass on the multiples of d inside a finite set. -/
def multiples (S : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S, if d ∣ n then w n else 0

variable {P Q S : Finset ℕ} {w : ℕ → ℝ} {A : ℝ}

private theorem pair_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hA : 0 ≤ A)
    (h₁ : multiples S w p ≤ A / p) (h₂ : p ≠ q → multiples S w (p * q) ≤ A / (↑(p * q) : ℝ)) :
    ∑ n ∈ S, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) * w n ≤
      A * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then A * (1 / (p : ℝ)) else 0) := by
  by_cases he : p = q
  · subst q
    calc
      _ = multiples S w p := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ _ := h₁.trans <| by
        simp only [ite_true, mul_one_div]
        exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes hp hq).2 he
    calc
      _ = multiples S w (p * q) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ _ := (h₂ he).trans_eq (by rw [ite_eq_right he, add_zero, Nat.cast_mul,
        mul_one_div, mul_one_div, div_mul_eq_div_div])

/-- A second-moment estimate valid both for counting measure and for a
weight carrying the square of a previous mark. -/
theorem mark_sq_weighted (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (hA : 0 ≤ A)
    (h₁ : ∀ p ∈ P, multiples S w p ≤ A / (p : ℝ))
    (h₂ : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → multiples S w (p * q) ≤ A / (↑(p * q) : ℝ)) :
    ∑ n ∈ S, mark P n ^ 2 * w n ≤ A + A / mass P := by
  let f (p n : ℕ) := if p ∣ n then (1 : ℝ) else 0
  have he (n : ℕ) : mark P n ^ 2 * w n =
      (mass P)⁻¹ ^ 2 * (∑ p ∈ P, ∑ q ∈ P, f p n * f q n * w n) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ P, _), Finset.sum_mul_sum, mul_assoc]
    simp only [Finset.sum_mul]
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hh : A + A / mass P =
      (mass P)⁻¹ ^ 2 * (A * mass P * mass P + A * mass P) := by
    field_simp
  rw [hh]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ S, f p n * f q n * w n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (A * (1 / (p : ℝ)) * (1 / (q : ℝ)) +
          (if p = q then A * (1 / (p : ℝ)) else 0)) :=
      Finset.sum_le_sum fun p h₃ => Finset.sum_le_sum fun q h₄ =>
        pair_le (hp p h₃) (hp q h₄) hA (h₁ p h₃) (h₂ p h₃ q h₄)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem square_bound {d : ℕ} (hd : 0 < d) (hs : Window S 256)
    (hp : ∀ p ∈ P, Nat.Prime p) (hm : 2 ≤ mass P)
    (hc : ∀ p ∈ P, Nat.Coprime d p) :
    multiples S (fun n => mark P n ^ 2 / (n : ℝ)) d ≤ 14 / (d : ℝ) := by
  let w (n : ℕ) := if d ∣ n then 1 / (n : ℝ) else 0
  have h (b : ℕ) (hb : 0 < b) (hdb : Nat.Coprime d b) :
      multiples S w b ≤ (9 / (d : ℝ)) / b := by
    calc
      _ = ∑ n ∈ S, (if d * b ∣ n then (1 : ℝ) else 0) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : d * b ∣ n ↔ d ∣ n ∧ b ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hdb.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hd' : d ∣ n <;> by_cases hb' : b ∣ n <;> simp [w, hiff, hd', hb']
      _ ≤ _ := by
        have hb' := window_multiples (j := 8) hs (Nat.mul_pos hd hb)
        norm_num only [Nat.cast_ofNat, Nat.cast_mul] at hb'
        rw [← div_mul_eq_div_div]
        exact hb'
  have hm' : 0 < mass P := by linarith
  calc
    _ = ∑ n ∈ S, mark P n ^ 2 * w n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hd' : d ∣ n <;> simp [w, hd', div_eq_mul_inv]
    _ ≤ 9 / (d : ℝ) + (9 / (d : ℝ)) / mass P :=
      mark_sq_weighted hp hm' (by positivity)
        (fun p h₁ => h p (hp p h₁).pos (hc p h₁))
        (fun p h₁ q h₂ _ => h (p * q) (Nat.mul_pos (hp p h₁).pos (hp q h₂).pos)
          ((hc p h₁).mul_right (hc q h₂)))
    _ ≤ _ := by
      field_simp
      linarith

/-- The two fixed marks are inserted before varying the length. -/
def fixed (P Q : Finset ℕ) (n : ℕ) : ℂ :=
  (↑(L n * mark P n * mark Q n) : ℂ)

/-- Liouville sequence viewed as a complex word. -/
def plain (n : ℕ) : ℂ := (L n : ℂ)

theorem L_sq {n : ℕ} (hn : 0 < n) : L n ^ 2 = 1 := by
  rw [L, ArithmeticFunction.liouville_apply hn.ne']
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem fixed_sign {p : ℕ} (hprime : Nat.Prime p) (hp : ∀ q ∈ P, Nat.Prime q)
    (hq : ∀ q ∈ Q, Nat.Prime q) (h₁ : p ∉ P) (h₂ : p ∉ Q) (n : ℕ) :
    fixed P Q (p * n) = -fixed P Q n := by
  have h₀ : ∀ q ∈ ({p} : Finset ℕ), Nat.Prime q := by simpa
  have hm := Finset.mem_singleton_self p
  rw [fixed, fixed, L_mul_prime hprime, mark_mul h₀ hp (by simpa using h₁) hm,
    mark_mul h₀ hq (by simpa using h₂) hm]
  push_cast
  ring

theorem fixed_norm (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (hmp : 2 ≤ mass P) (hmq : 2 ≤ mass Q) :
    NormBound (fixed P Q) := by
  intro S hs
  have hc (q : ℕ) (hq' : q ∈ Q) (p : ℕ) (hp' : p ∈ P) : Nat.Coprime q p := by
    apply (Nat.coprime_primes (hq q hq') (hp p hp')).2
    rintro rfl
    exact Finset.disjoint_left.mp hd hp' hq'
  have hm : 0 < mass Q := by linarith
  calc
    _ = ∑ n ∈ S, mark Q n ^ 2 * (mark P n ^ 2 / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [fixed, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        L_sq (hs.positive n hn)]
      ring
    _ ≤ 14 + 14 / mass Q := mark_sq_weighted hq hm (by norm_num)
      (fun q h => square_bound (hq q h).pos hs hp hmp (hc q h))
      (fun q h₁ b h₂ _ => square_bound (Nat.mul_pos (hq q h₁).pos (hq b h₂).pos) hs hp hmp
        (fun p h => (hc q h₁ p h).mul_left (hc b h₂ p h)))
    _ ≤ _ := by
      field_simp
      linarith

end Chowla.Ladder
