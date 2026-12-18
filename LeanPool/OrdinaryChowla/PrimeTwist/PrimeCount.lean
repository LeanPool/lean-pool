/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Zeta

/-!
# Counting primes in a real dyadic range

The GRH bridge gives the needed dyadic cardinality comparison even with
the half-open endpoint convention. An interior interval keeps endpoint
rounding out of the lower bound.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

open Finset

/-- Primes in the half-open dyadic range. -/
def dyadicPrimes (Q : ℝ) : Finset ℕ := (Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter Nat.Prime

theorem mem_dyadicPrimes {Q : ℝ} {p : ℕ} :
    p ∈ dyadicPrimes Q ↔ Q ≤ p ∧ (p : ℝ) < 2 * Q ∧ p.Prime := by
  simp only [dyadicPrimes, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_assoc]

theorem eventually_theta_close (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 16 := by
  obtain ⟨C, hC⟩ := chebyshev_psi_of_zeta (zetaNonvanishing_of_GRH hGRH)
  have hlim := isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hC0 : 0 < |C| + 2 := by positivity
  have hsmall := hlim.def (show 0 < (1 / 16 : ℝ) / (|C| + 2) by positivity)
  filter_upwards [eventually_ge_atTop 4, hsmall] with x hx hs
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hlog4 : Real.log x ≤ Real.log x ^ 4 := by
    simpa using pow_le_pow_right₀ hlog (show 1 ≤ 4 by norm_num)
  change ‖Real.log x ^ (4 : ℝ)‖ ≤ _ * ‖x ^ ((1 : ℝ) / 2)‖ at hs
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  calc
    _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt x * Real.log x ^ 4 + |C| * Real.sqrt x * Real.log x ^ 4 := by
      rw [abs_sub_comm (Chebyshev.theta x)]
      exact add_le_add (hθ.trans (mul_le_mul_of_nonneg_left hlog4 (by positivity)))
        ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
    _ = (|C| + 2) * Real.sqrt x * Real.log x ^ 4 := by ring
    _ ≤ (|C| + 2) * Real.sqrt x * ((1 / 16 : ℝ) / (|C| + 2) * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = x / 16 := by
      field_simp
      nlinarith [Real.sq_sqrt hx0.le]

/-- The lower bound needed to express the principal contribution using the actual
number of primes in the interval. -/
theorem eventually_dyadic_lower (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, Q / Real.log Q ≤ 8 * (dyadicPrimes Q).card := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (eventually_theta_close hGRH)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop x₀] with Q hQ h₀
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  let x := 3 * Q / 2
  have hQx : Q ≤ x := by unfold x; linarith
  have hx2 : x < 2 * Q := by unfold x; linarith
  have hθ : Q / 4 ≤ Chebyshev.theta x - Chebyshev.theta Q := by
    have h₁ := (abs_le.mp (hx₀ Q h₀)).2
    have h₂ := (abs_le.mp (hx₀ x (h₀.trans hQx))).1
    unfold x at *
    linarith
  let S := (Ioc 0 ⌊Q⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,
      (mem_Ioc.mp hp).2.trans (Nat.floor_mono hQx)⟩, hp'⟩
  have hsub : T \ S ⊆ dyadicPrimes Q := by
    intro p hp
    obtain ⟨hpt, hps⟩ := mem_sdiff.mp hp
    obtain ⟨hpt, hp'⟩ := mem_filter.mp hpt
    obtain ⟨hp₀, hpx⟩ := mem_Ioc.mp hpt
    have hqp : ⌊Q⌋₊ < p := lt_of_not_ge (fun h => hps (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp₀, h⟩, hp'⟩))
    exact mem_dyadicPrimes.mpr ⟨(Nat.floor_lt hQ0.le |>.mp hqp).le,
      lt_of_le_of_lt ((Nat.le_floor_iff (hQ0.le.trans hQx)).mp hpx) hx2, hp'⟩
  have hu : Chebyshev.theta x - Chebyshev.theta Q ≤
      (dyadicPrimes Q).card * (2 * Real.log Q) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hST, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.one_lt.le))).trans ?_
    refine sum_le_sum (fun p hp => ?_)
    obtain ⟨hpQ, hp₂, _⟩ := mem_dyadicPrimes.mp hp
    have hp0 : 0 < (p : ℝ) := hQ0.trans_le hpQ
    have := Real.log_le_log hp0 (show (p : ℝ) ≤ Q ^ 2 by nlinarith)
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  rw [div_le_iff₀ hlog]
  linarith

end Chowla.PrimeTwist
