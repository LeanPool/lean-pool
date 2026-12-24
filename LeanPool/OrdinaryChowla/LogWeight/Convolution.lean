/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Powers
public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The elementary log-weighted convolution for Liouville twists

For any constant c the kernel (λ Λ + c)χ convolved with λχ gives
λχ log plus c χ times the sum of λ over divisors. This last divisor
sum has absolute value at most one by multiplication over prime powers.
-/

@[expose] public noncomputable section
open Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
namespace Chowla.LogWeight

private theorem alternating (k : ℕ) :
    let a := ∑ i ∈ range k, (-1 : ℤ) ^ i
    0 ≤ a ∧ a ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, pow_zero]
    omega

theorem divisor_sum_le (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, ArithmeticFunction.liouville d ∧
      ∑ d ∈ n.divisors, ArithmeticFunction.liouville d ≤ 1 := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp, mul_one]
    exact alternating _
  intro a b _ _ hab ha hb
  have h := (ArithmeticFunction.isMultiplicative_liouville.mul
    ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime hab
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h]
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul _)⟩

theorem sum_hyperbola {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (x : ℕ) :
    ∑ n ∈ Icc 1 x, ∑ d ∈ n.divisors, f d (n / d) =
    ∑ d ∈ Icc 1 x, ∑ m ∈ Icc 1 (x / d), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a => ⟨a.2, a.1 / a.2⟩)
    (fun a => ⟨a.1 * a.2, a.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n, d⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    have hd := Nat.pos_of_mem_divisors h.2
    have hdn := Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_divisors h.2)
    exact ⟨⟨hd, hdn.trans h.1.2⟩, Nat.div_pos hdn hd, Nat.div_le_div_right h.1.2⟩
  · rintro ⟨d, m⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    have hd : 0 < d := h.1.1
    have hm : 0 < m := h.2.1
    have hx := (Nat.le_div_iff_mul_le hd).mp h.2.2
    rw [Nat.mul_comm] at hx
    exact ⟨⟨Nat.mul_pos hd hm, hx⟩, Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, (Nat.mul_pos hd hm).ne'⟩⟩
  · rintro ⟨n, d⟩ h
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp [Nat.mul_div_cancel' hd]
  · rintro ⟨d, m⟩ h
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ hd]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- Liouville coefficient twisted by the character. -/
def coeff (n : ℕ) : ℂ := (L n : ℂ) * χ n
/-- Twisted Liouville–von Mangoldt kernel with constant correction. -/
def kernel (c : ℂ) (n : ℕ) : ℂ := ((L n : ℂ) * (Λ n : ℂ) + c) * χ n
/-- Correction term involving the divisor sum of Liouville. -/
def correction (c : ℂ) (n : ℕ) : ℂ :=
  c * χ n * (∑ d ∈ n.divisors, (L d : ℂ))

theorem norm_L (n : ℕ) : ‖(L n : ℂ)‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [h, L]
  simp [L, ArithmeticFunction.liouville_apply h]

theorem coeff_one (n : ℕ) : ‖coeff χ n‖ ≤ 1 := by
  rw [coeff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_L _)).trans (χ.norm_le_one _)

theorem coeff_mul (d m : ℕ) : coeff χ (d * m) = coeff χ d * coeff χ m := by
  simp only [coeff, L, ArithmeticFunction.liouville_apply_mul, Int.cast_mul,
    Complex.ofReal_mul, Nat.cast_mul, map_mul]
  ring

theorem norm_correction (c : ℂ) (n : ℕ) : ‖correction χ c n‖ ≤ ‖c‖ := by
  have h : ‖∑ d ∈ n.divisors, (L d : ℂ)‖ ≤ 1 := by
    simp only [L, ← Complex.ofReal_sum, ← Int.cast_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by exact_mod_cast (divisor_sum_le n).1)]
    exact_mod_cast (divisor_sum_le n).2
  rw [correction, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h).trans
    (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))

theorem identity (c : ℂ) (n : ℕ) :
    coeff χ n * (Real.log n : ℂ) =
      (∑ d ∈ n.divisors, coeff χ d * kernel χ c (n / d)) - correction χ c n := by
  have h : ∑ d ∈ n.divisors, (Λ (n / d) : ℂ) = (Real.log n : ℂ) := by
    rw [← Nat.sum_divisorsAntidiagonal (fun _ m => (Λ m : ℂ)),
      Nat.sum_divisorsAntidiagonal' (fun _ m => (Λ m : ℂ)), ← Complex.ofReal_sum,
      ArithmeticFunction.vonMangoldt_sum]
  rw [eq_sub_iff_add_eq, ← h, correction, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hn := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hχ : χ (d : ℕ) * χ (n / d : ℕ) = χ n := by rw [← map_mul, ← Nat.cast_mul, hn]
  have hL : (L d : ℂ) * (L (n / d) : ℂ) = (L n : ℂ) := by
    simp only [L, ← Complex.ofReal_mul, ← Int.cast_mul, ← ArithmeticFunction.liouville_apply_mul,
      hn]
  simp only [kernel, coeff, ← hχ, ← hL]
  ring

theorem weighted_sum (c : ℂ) (x : ℕ) :
    (∑ n ∈ Icc 1 x, coeff χ n * (Real.log n : ℂ)) =
    (∑ d ∈ Icc 1 x, coeff χ d * ∑ m ∈ Icc 1 (x / d), kernel χ c m) -
    ∑ n ∈ Icc 1 x, correction χ c n := by
  simp_rw [identity χ c, sum_sub_distrib, mul_sum]
  rw [sum_hyperbola (fun d m => coeff χ d * kernel χ c m)]

end Chowla.LogWeight
