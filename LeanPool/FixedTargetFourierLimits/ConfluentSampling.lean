/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentDual

/-! # Finite inversion of the confluent sampling matrix -/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace C153.ConfluentDual

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- A row of the sampling matrix in the falling-factorial coordinates of Eq. (A6). -/
def sample (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (c : ι → ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, ∑ k ∈ Finset.range (μ i), c i k * jet (X ^ j) (a i) k

/-- The derivative-matrix entry is the falling-factorial entry used in Eq. (A6). -/
theorem jet_X_pow_eq_descFactorial (j k : ℕ) (z : ℂ) :
    jet (X ^ j) z k = (j.descFactorial k : ℂ) * z ^ (j - k) := by
  have hX : (X ^ j : ℂ[X]) = monomial j 1 := X_pow_eq_monomial j
  rw [jet, taylor_coeff, hX, hasseDeriv_monomial, eval_monomial, mul_one,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private theorem jet_as_sum (p : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) (a : ℂ) (k : ℕ) :
    jet p a k = ∑ j ∈ Finset.range N, p.coeff j * jet (X ^ j) a k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hN]
  simp only [jet, map_sum, taylor_mul, taylor_C]
  rw [← lcoeff_apply, map_sum, Finset.mul_sum]
  simp only [lcoeff_apply, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Multiplying the sample vector by the coefficients of the explicit cardinal
polynomial recovers the corresponding falling-factorial coefficient exactly. -/
theorem recover_coefficient (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (c : ι → ℕ → ℂ)
    (ha : Function.Injective a) {r : ι} (hr : r ∈ s) {t : ℕ} (ht : t < μ r) :
    c r t = ∑ j ∈ Finset.range (∑ i ∈ s, μ i),
      (fundamental s a μ r t).coeff j * sample s a μ c j := by
  let p := fundamental s a μ r t
  let N := ∑ i ∈ s, μ i
  have hN : p.natDegree < N := degree_fundamental_lt s a μ r hr t ht
  change c r t = ∑ j ∈ Finset.range N, p.coeff j * sample s a μ c j
  calc
    c r t = ∑ i ∈ s, ∑ k ∈ Finset.range (μ i), c i k * jet p (a i) k := by
      symm
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single t]
        · simp [p, jet_fundamental s a μ ha r r hr t t ht]
        · intro k hk hkt
          simp [p, jet_fundamental s a μ ha r r hr t k (Finset.mem_range.mp hk), hkt]
        · simp [Finset.mem_range.mpr ht]
      · intro i hi hir
        exact Finset.sum_eq_zero fun k hk => by
          simp [p, jet_fundamental s a μ ha r i hi t k (Finset.mem_range.mp hk), hir]
      · simp [hr]
    _ = ∑ j ∈ Finset.range N, p.coeff j * sample s a μ c j := by
      simp only [sample]
      simp_rw [jet_as_sum p hN, Finset.mul_sum]
      calc
        _ = ∑ i ∈ s, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (μ i),
            c i k * (p.coeff j * jet (X ^ j) (a i) k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j ∈ Finset.range N, ∑ i ∈ s, ∑ k ∈ Finset.range (μ i),
            c i k * (p.coeff j * jet (X ^ j) (a i) k) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro k _
          ring

/-- The cardinal-polynomial coefficient norm controls the finite sampling inverse
on each selected falling-factorial coefficient. -/
theorem norm_coefficient_le_sample_error (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ)
    (c : ι → ℕ → ℂ) (ha : Function.Injective a) {r : ι} (hr : r ∈ s) {t : ℕ} (ht : t < μ r)
    (ε : ℝ) (hε : ∀ j < ∑ i ∈ s, μ i, ‖sample s a μ c j‖ ≤ ε) :
    ‖c r t‖ ≤ (∑ j ∈ Finset.range (∑ i ∈ s, μ i), ‖(fundamental s a μ r t).coeff j‖) * ε := by
  rw [recover_coefficient s a μ c ha hr ht, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hε j (Finset.mem_range.mp hj)) (norm_nonneg _)

end

end C153.ConfluentDual
