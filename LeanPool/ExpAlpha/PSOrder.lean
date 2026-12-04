/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Algebra.Rat
public import LeanPool.ExpAlpha.WronskianOrder
public import LeanPool.ExpAlpha.Family
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Order of vanishing at 0 in terms of formal power series; multiplication by exp(s x).
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

theorem E_eq_rescale (w : K) : E w = PowerSeries.rescale w (PowerSeries.exp K) := by
  classical
  ext n
  rw [coeff_E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem E_add (a b : K) : E (a + b) = E a * E b := by
  classical
  rw [E_eq_rescale, E_eq_rescale, E_eq_rescale]
  exact (PowerSeries.exp_mul_exp_eq_exp_add a b).symm

/-- a combination vanishes to order `T` at `0` iff `X^T` divides its power series -/
theorem mem_vanishG_iff_dvd (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T : ℕ) :
    lam ∈ vanishG ω P 0 T ↔ PowerSeries.X ^ T ∣ gps ω P lam 0 := by
  classical
  constructor
  · intro h
    have h1 := X_pow_dvd_gps ω P lam T (fun m hm => by
      have h2 := h m hm
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using h2) 0
    rwa [Nat.sub_zero] at h1
  · intro h m hm
    have h0 := PowerSeries.X_pow_dvd_iff.mp h m hm
    have h1 := coeff_gps ω P lam m 0
    rw [h0, zero_mul, zero_add, coeff_zero_gps] at h1
    simp only [Polynomial.coeff_zero_eq_eval_zero] at h1
    exact h1.symm

theorem gps_shift (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (s : K) :
    gps (fun a => ω a + s) P lam 0 = gps ω P lam 0 * E s := by
  classical
  unfold gps fps
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Q_zero]
  rw [E_add, smul_mul_assoc, mul_assoc]

/-- multiplying all functions by `exp (s x)` does not lower the order of vanishing at `0` -/
theorem vanishG_shift (ω : ι → K) (P : ι → K[X]) (s : K) (T : ℕ) (lam : ι → K)
    (h : lam ∈ vanishG ω P 0 T) : lam ∈ vanishG (fun a => ω a + s) P 0 T := by
  classical
  rw [mem_vanishG_iff_dvd] at h ⊢
  rw [gps_shift]
  exact Dvd.dvd.mul_right h _

end ExpAlpha
