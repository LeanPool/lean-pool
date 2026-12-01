/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Proof

/-!
# The reduction modulo the hypercube equalities

For variables `xᵢ = X i`, `i : τ`, the equalities `xᵢ² = 1` (`SoS.cubeSystem τ`) let every
exponent be taken mod `2`:

* `SoS.DerivesEq.X_pow_sub_X_pow_mod_two`: `xₐ^b = xₐ^{b mod 2}`, a derived equality in degree `b`
  and size `b`, by `x^{c+2} - x^c = x^c (x² - 1)`.
* **The reduction** (`SoS.DerivesEq.sub_cubeReduce`): a polynomial `p` equals its reduction
  `SoS.cubeReduce p`, the polynomial with every exponent taken mod `2` (`SoS.parityExp`), a derived
  equality in degree `deg p` and size `deg p ‖p‖₁`, monomial by monomial.

So a pseudo-expectation of degree at least `deg p` that satisfies `xᵢ² = 1` has
`𝔼 p = 𝔼 (cubeReduce p)` (`SoS.DerivesEq.apply_eq_zero`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {τ : Type*}

/-- An exponent vector with every exponent taken mod `2`. -/
noncomputable def parityExp (m : τ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.mapRange (· % 2) (Nat.zero_mod 2) m

theorem parityExp_apply (m : τ →₀ ℕ) (i : τ) : parityExp m i = m i % 2 :=
  Finsupp.mapRange_apply ..

private theorem parityExp_single_add {a : τ} {b : ℕ} {f : τ →₀ ℕ} (ha : a ∉ f.support) :
    parityExp (Finsupp.single a b + f) = Finsupp.single a (b % 2) + parityExp f := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, not_not] at ha
  simp only [parityExp_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    simp [ha]
  · simp

/-- The reduction of a polynomial modulo `xᵢ² = 1`: every exponent taken mod `2`. -/
noncomputable def cubeReduce (p : MvPolynomial τ ℝ) : MvPolynomial τ ℝ :=
  ∑ m ∈ p.support, monomial (parityExp m) (p.coeff m)

namespace DerivesEq

/-- `xₐ^b = xₐ^{b mod 2}` from `xᵢ² = 1`, a derived equality in degree `b` and size `b`. -/
theorem X_pow_sub_X_pow_mod_two (a : τ) (b : ℕ) :
    DerivesEq (cubeSystem τ) b b (X a ^ b - X a ^ (b % 2)) := by
  have hdeg : (X a ^ 2 - 1 : MvPolynomial τ ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X_pow _ _).le (by simp))
  have hj : ∀ j ∈ range (b / 2), DerivesEq (cubeSystem τ) b 2
      (X a ^ (b % 2 + 2 * j) * (X a ^ 2 - 1)) := fun j hj ↦ by
    refine (ideal (X_sq_sub_one_mem_cubeSystem a) _ ?_).mono_size ?_
    · have := mem_range.1 hj
      rw [totalDegree_X_pow]
      omega
    · rw [coeffNorm1_X_pow, one_mul]
      exact (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow a 2).le coeffNorm1_one.le).trans_eq
        one_add_one_eq_two
  refine ((sum _ hj).mono_size ?_).congr ?_
  · rw [sum_const, card_range, nsmul_eq_mul]
    exact_mod_cast (by omega : b / 2 * 2 ≤ b)
  · have e : ∀ j, (X a ^ (b % 2 + 2 * j) * (X a ^ 2 - 1) : MvPolynomial τ ℝ) =
        X a ^ (b % 2 + 2 * (j + 1)) - X a ^ (b % 2 + 2 * j) := fun j ↦ by ring
    simp only [e]
    rw [sum_range_sub (fun j ↦ (X a : MvPolynomial τ ℝ) ^ (b % 2 + 2 * j)), Nat.mod_add_div,
      mul_zero, add_zero]

/-- A monomial `x^m` equals `x^{m mod 2}` from `xᵢ² = 1`, in degree `|m|` and size `|m|`. -/
private theorem monomial_sub_monomial_parityExp (m : τ →₀ ℕ) :
    DerivesEq (cubeSystem τ) m.degree m.degree (monomial m 1 - monomial (parityExp m) 1) := by
  induction m using Finsupp.induction with
  | zero => simpa [parityExp] using zero (cubeSystem τ) 0 le_rfl
  | single_add a b f ha hb ih =>
    have hd : (Finsupp.single a b + f).degree = b + f.degree := by
      rw [map_add, Finsupp.degree_single]
    have hcd : (monomial (parityExp f) (1 : ℝ)).totalDegree ≤ f.degree :=
      (totalDegree_monomial_le _ _).trans (Finsupp.degree_mono fun i ↦ by
        rw [parityExp_apply]; exact Nat.mod_le _ _)
    have t₁ := (ih.mul_left (X a ^ b)).mono (k' := b + f.degree)
      (by rw [totalDegree_X_pow]) (le_of_eq (by rw [coeffNorm1_X_pow, one_mul]))
    have t₂ := ((X_pow_sub_X_pow_mod_two a b).mul_left (monomial (parityExp f) 1)).mono
      (k' := b + f.degree) (by omega)
      (le_of_eq (by rw [coeffNorm1_monomial, abs_one, one_mul]))
    rw [hd]
    refine ((t₁.add t₂).mono_size ?_).congr ?_
    · push_cast
      linarith
    · rw [parityExp_single_add ha, monomial_single_add, monomial_single_add]
      ring

/-- **The reduction**: `p` equals its reduction modulo `xᵢ² = 1` (every exponent taken mod `2`),
a derived equality in degree `deg p` and size `deg p ‖p‖₁`. -/
theorem sub_cubeReduce (p : MvPolynomial τ ℝ) :
    DerivesEq (cubeSystem τ) p.totalDegree (p.totalDegree * coeffNorm1 p) (p - cubeReduce p) := by
  have hm : ∀ m ∈ p.support, DerivesEq (cubeSystem τ) p.totalDegree
      (|p.coeff m| * p.totalDegree)
      (C (p.coeff m) * (monomial m 1 - monomial (parityExp m) 1)) := fun m hm ↦ by
    have hdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
    exact ((monomial_sub_monomial_parityExp m).C_mul (p.coeff m)).mono hdeg
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (abs_nonneg _))
  refine ((sum p.support hm).mono_size (le_of_eq ?_)).congr ?_
  · rw [coeffNorm1, mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  · calc _ = ∑ m ∈ p.support, (monomial m (p.coeff m) - monomial (parityExp m) (p.coeff m)) :=
          sum_congr rfl fun m _ ↦ by rw [mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
      _ = p - cubeReduce p := by rw [sum_sub_distrib, ← p.as_sum, cubeReduce]

end DerivesEq

end SoS
