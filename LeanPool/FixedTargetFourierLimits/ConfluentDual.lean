/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentSpacing
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Fundamental polynomials for the confluent sampling matrix -/

@[expose] public section

open scoped BigOperators PowerSeries Polynomial
open Polynomial

namespace C153.ConfluentDual

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The normalized product vanishing at each node except the distinguished one. -/
def lagrangeFactor (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι) : ℂ[X] :=
  ∏ i ∈ s.erase r, (C (a r - a i)⁻¹ * (X - C (a i))) ^ μ i

private theorem constantCoeff_shift_lagrangeFactor (s : Finset ι) (a : ι → ℂ)
    (μ : ι → ℕ) (r : ι) (ha : Function.Injective a) :
    PowerSeries.constantCoeff ((lagrangeFactor s a μ r).taylor (a r) : ℂ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, taylor_coeff_zero]
  change evalRingHom (a r) (lagrangeFactor s a μ r) = 1
  rw [lagrangeFactor, map_prod]
  apply Finset.prod_eq_one
  intro i hi
  have hne : a r - a i ≠ 0 := sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hi).symm)
  simp [hne]

/-- The reciprocal Taylor series used for the truncation in Appendix A.3. -/
def beta (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι) : ℂ⟦X⟧ :=
  ((lagrangeFactor s a μ r).taylor (a r) : ℂ⟦X⟧)⁻¹

private theorem shifted_lagrangeFactor (s : Finset ι) (a : ι → ℂ)
    (μ : ι → ℕ) (r : ι) (ha : Function.Injective a) :
    ((lagrangeFactor s a μ r).taylor (a r) : ℂ⟦X⟧) =
      ∏ i ∈ s.erase r, (1 + PowerSeries.C (a r - a i)⁻¹ * PowerSeries.X) ^ μ i := by
  let hom := (coeToPowerSeries.ringHom (R := ℂ)).comp (taylorAlgHom (a r)).toRingHom
  change hom (lagrangeFactor s a μ r) = _
  rw [lagrangeFactor, map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_pow]
  congr 1
  change (((C (a r - a i)⁻¹ * (X - C (a i))).taylor (a r)) : ℂ⟦X⟧) = _
  have hne : a r - a i ≠ 0 := sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hi).symm)
  simp only [taylor_mul, map_sub, taylor_C, taylor_X]
  rw [add_sub_assoc, ← map_sub, mul_add, ← map_mul, inv_mul_cancel₀ hne]
  simp [add_comm]

/-- The reciprocal coefficients of the actual distinguished-node polynomial obey the
spacing-dependent binomial bound in Appendix A.3, Eq. (A7). -/
theorem norm_coeff_beta_le (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι)
    (ha : Function.Injective a) (d : ℝ) (hd : 0 < d)
    (hgap : ∀ i ∈ s.erase r, d ≤ ‖a r - a i‖)
    (A : ℕ) (hA : (∑ i ∈ s.erase r, μ i) = A) (hpos : 0 < A) (k : ℕ) :
    ‖PowerSeries.coeff k (beta s a μ r)‖ ≤ d⁻¹ ^ k * ((A + k - 1).choose k : ℝ) := by
  rw [beta, shifted_lagrangeFactor s a μ r ha]
  exact ConfluentSpacing.norm_coeff_inverse_translated_product_le
    (s.erase r) (fun i => a r - a i) μ d hd hgap A hA hpos k

/-- The Hermite cardinal polynomial in Eq. (A7), with the ordinary derivative normalization. -/
def fundamental (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι) (t : ℕ) : ℂ[X] :=
  C (t.factorial : ℂ)⁻¹ * ((X - C (a r)) ^ t * (lagrangeFactor s a μ r *
    (PowerSeries.trunc (μ r - t) (beta s a μ r)).taylor (-a r)))

/-- The ordinary polynomial derivative jet, expressed in terms of Taylor coefficients. -/
def jet (p : ℂ[X]) (z : ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ) * (p.taylor z).coeff k

/-- The ordinary derivative equals the corresponding factorial times the Taylor coefficient. -/
theorem jet_eq_iteratedDerivative (p : ℂ[X]) (z : ℂ) (k : ℕ) :
    jet p z k = ((derivative^[k]) p).eval z := by
  rw [← congrFun (factorial_smul_hasseDeriv (R := ℂ) k) p]
  simp [jet, taylor_coeff, nsmul_eq_mul]

private theorem coeff_mul_trunc_inverse {L : ℂ[X]} (hL : PowerSeries.constantCoeff
    (L : ℂ⟦X⟧) ≠ 0) {n k : ℕ} (hk : k < n) :
    (L * PowerSeries.trunc n (L : ℂ⟦X⟧)⁻¹).coeff k = if k = 0 then 1 else 0 := by
  have hh := PowerSeries.trunc_mul_trunc (n := n) (L : ℂ⟦X⟧) (L : ℂ⟦X⟧)⁻¹
  rw [PowerSeries.mul_inv_cancel _ hL] at hh
  have hh' := congrArg (fun p : ℂ[X] => p.coeff k) hh
  simpa only [PowerSeries.coeff_trunc, ite_eq_left hk, coeff_coe, ← coe_mul, PowerSeries.coeff_one]
    using hh'

private theorem jet_fundamental_same (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι)
    (ha : Function.Injective a) (t k : ℕ) (hk : k < μ r) :
    jet (fundamental s a μ r t) (a r) k = if k = t then 1 else 0 := by
  simp only [jet, fundamental, taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C,
    taylor_taylor, add_neg_cancel, taylor_zero, coeff_C_mul, coeff_X_pow_mul']
  by_cases hkt : t ≤ k
  · rw [ite_eq_left hkt]
    have hk' : k - t < μ r - t := by omega
    rw [beta, coeff_mul_trunc_inverse (by simp [constantCoeff_shift_lagrangeFactor s a μ r ha]) hk']
    by_cases hkt' : k = t
    · subst k
      have hfac : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
      simp [hfac]
    · have hsub : k - t ≠ 0 := by omega
      simp [hsub, hkt']
  · rw [ite_eq_right hkt, ite_eq_right (show k ≠ t by omega), mul_zero, mul_zero]

private theorem jet_fundamental_other (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) {r i : ι}
    (hi : i ∈ s) (hir : i ≠ r) (t k : ℕ) (hk : k < μ i) :
    jet (fundamental s a μ r t) (a i) k = 0 := by
  have hi' : i ∈ s.erase r := Finset.mem_erase.mpr ⟨hir, hi⟩
  have hfactor : ((X - C (a i)) ^ μ i) ∣ lagrangeFactor s a μ r := by
    unfold lagrangeFactor
    rw [← Finset.mul_prod_erase _ _ hi', mul_pow, mul_assoc, mul_left_comm]
    exact dvd_mul_right _ _
  have hfund : ((X - C (a i)) ^ μ i) ∣ fundamental s a μ r t := by
    unfold fundamental
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfactor _) _) _
  obtain ⟨q, hq⟩ := hfund
  simp only [jet, hq, taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hk), mul_zero]

/-- The ordinary derivative matrix sends the explicit fundamental polynomials to the
Kronecker basis for all prescribed node/multiplicity pairs. -/
theorem jet_fundamental (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (ha : Function.Injective a)
    (r t_node : ι) (ht_node : t_node ∈ s) (t k : ℕ) (hk : k < μ t_node) :
    jet (fundamental s a μ r t) (a t_node) k = if t_node = r ∧ k = t then 1 else 0 := by
  by_cases hi : t_node = r
  · subst t_node
    simpa using jet_fundamental_same s a μ r ha t k hk
  · simpa [hi] using jet_fundamental_other s a μ ht_node hi t k hk

/-- Each cardinal polynomial fits in the original finite coefficient space. -/
theorem degree_fundamental_lt (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (r : ι) (hr : r ∈ s)
    (t : ℕ) (ht : t < μ r) : (fundamental s a μ r t).natDegree < ∑ i ∈ s, μ i := by
  have hL : (lagrangeFactor s a μ r).natDegree ≤ ∑ i ∈ s.erase r, μ i := by
    refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [mul_one] using
      natDegree_pow_le_of_le (μ i) ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C (a i)))
  have hT : ((PowerSeries.trunc (μ r - t) (beta s a μ r)).taylor (-a r)).natDegree < μ r - t := by
    rw [natDegree_taylor]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show μ r - t ≠ 0 by omega)
    rw [hn, Nat.succ_eq_add_one]
    exact PowerSeries.natDegree_trunc_lt _ _
  have hX := natDegree_pow_le_of_le t (show (X - C (a r) : ℂ[X]).natDegree ≤ 1 by simp)
  rw [mul_one] at hX
  have hdeg : (fundamental s a μ r t).natDegree ≤
      t + ((∑ i ∈ s.erase r, μ i) +
        ((PowerSeries.trunc (μ r - t) (beta s a μ r)).taylor (-a r)).natDegree) :=
    (natDegree_C_mul_le (t.factorial : ℂ)⁻¹ _).trans
      (natDegree_mul_le_of_le hX (natDegree_mul_le_of_le hL le_rfl))
  rw [← Finset.add_sum_erase _ _ hr]
  omega

end

end C153.ConfluentDual
