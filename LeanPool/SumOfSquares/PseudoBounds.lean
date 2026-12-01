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

public import LeanPool.SumOfSquares.PseudoExpectation
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bounds for pseudo-expectations under a ball constraint

If a degree-`ℓ` pseudo-expectation `𝔼` satisfies an explicit ball `B - ∑ i, xᵢ² ≥ 0` up to `η`,
its moments and values of degree at most `2 ⌊ℓ/2⌋` are bounded, using only its positivity on
squares and the ball constraint with multipliers that are squares of monomials. This bounds the
region the sum-of-squares algorithm searches, and suffices for analyses in which the
pseudo-expectation found by the solver is used directly.

* `SoS.PseudoExpectation.abs_apply_monomial_le`: every moment of degree at most `2 ⌊ℓ/2⌋` is at
  most `c^(ℓ / 2)` in absolute value, `c = 1 + |B| + η ‖B - ∑ i, xᵢ²‖₂`.
* `SoS.PseudoExpectation.abs_apply_le`: `|𝔼 f| ≤ ‖f‖₁ c^(ℓ / 2)` for `deg f ≤ 2 ⌊ℓ/2⌋`.

**Proof.** For the even moments, by induction on `α`: `x^(2α) ≤ x^(2α') ∑ j, xⱼ²` for
`α = α' + eᵢ`, and `𝔼[x^(2α') ∑ j, xⱼ²] = B 𝔼[x^(2α')] - 𝔼[x^(2α') f] ≤ |B| c^|α'| + η ‖f‖₂` for
`f = B - ∑ i, xᵢ²`. Every other moment is `𝔼[xᵅ xᵝ]` with `|α|, |β| ≤ ℓ / 2`, at most
`(𝔼[x^(2α)] + 𝔼[x^(2β)]) / 2` in absolute value.

## References

* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*}

/-! ### Bounded moments -/

namespace PseudoExpectation

variable {ℓ : ℕ}

/-- **Bounded moments.** If `𝔼` satisfies up to `η` a system containing the explicit bound
`f = B - ∑ i, xᵢ² ≥ 0`, then every moment of degree at most `2 ⌊ℓ/2⌋` is at most `c^(ℓ / 2)` in
absolute value, where `c = 1 + |B| + η ‖f‖₂`.

No SoS source found; the proof of [Lau09, Proposition 6.2(ii)] bounds, for the moment relaxation
with the constraint `R² - ∑ xᵢ² ≥ 0` satisfied exactly, every moment of order at most `2t` by `|y_γ|
≤ R^{|γ|}`, which is sharper for exact satisfaction; here the constraint is satisfied up to `η`, and
values are bounded too. -/
theorem abs_apply_monomial_le [Fintype σ] (E : PseudoExpectation σ ℓ)
    {A : System σ} {η : ℝ} (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) {B : ℝ}
    (hB : (C B - ∑ i, X i ^ 2) ∈ A.ineq) {m : σ →₀ ℕ} (hm : m.degree ≤ 2 * (ℓ / 2)) :
    |E (monomial m 1)| ≤ (1 + |B| +
      η * coeffNorm ((C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ))) ^ (ℓ / 2) := by
  classical
  set f : MvPolynomial σ ℝ := C B - ∑ i, X i ^ 2 with hf
  set b := B with hb
  set c := 1 + |b| + η * coeffNorm (f) with hc
  have hc1 : 1 ≤ c := by
    have := mul_nonneg hη (coeffNorm_nonneg (f))
    have := abs_nonneg b
    linarith
  have hfr : f = C b - ∑ i, X i ^ 2 := by simp [hf, hb]
  have hdegf : f.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ ↦ by simp [totalDegree_X_pow])))
  -- The even moments: `𝔼[x^(2α)] ≤ c^|α|` for `|α| ≤ ℓ / 2`.
  have heven : ∀ k : ℕ, ∀ α : σ →₀ ℕ, α.degree = k → 2 * k ≤ ℓ →
      E (monomial α 1 * monomial α 1) ≤ c ^ k := by
    intro k
    induction k with
    | zero =>
      intro α hα _
      rw [(Finsupp.degree_eq_zero_iff α).1 hα, ← C_apply, ← map_mul, mul_one, C_1, map_one,
        pow_zero]
    | succ k ih =>
      intro α hα hk
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra! h
        rw [show α = 0 from Finsupp.ext h, _root_.map_zero] at hα
        omega
      obtain ⟨α', rfl⟩ : ∃ α', α = α' + Finsupp.single i 1 :=
        ⟨α - Finsupp.single i 1,
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      have hα' : α'.degree = k := by
        rw [_root_.map_add, Finsupp.degree_single] at hα
        omega
      set g : MvPolynomial σ ℝ := monomial α' 1
      have hgdeg : g.totalDegree = k := by rw [totalDegree_monomial_one, hα']
      -- `x^(2α') ∑ j, xⱼ²` is the sum of the squares `(x^α' xⱼ)²`, one of which is `x^(2α)`.
      have hsum : g * g * ∑ j, X j ^ 2 = ∑ j, monomial (α' + Finsupp.single j 1) (1 : ℝ) *
          monomial (α' + Finsupp.single j 1) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [monomial_add_single, pow_one]
        ring
      have hle : E (monomial (α' + Finsupp.single i 1) 1 * monomial (α' + Finsupp.single i 1) 1)
          ≤ E (g * g * ∑ j, X j ^ 2) := by
        rw [hsum, map_sum]
        refine Finset.single_le_sum (f := fun j ↦ E (monomial (α' + Finsupp.single j 1) 1 *
          monomial (α' + Finsupp.single j 1) 1)) (fun j _ ↦ E.map_mul_self_nonneg ?_)
          (Finset.mem_univ i)
        rw [totalDegree_monomial_one, _root_.map_add, Finsupp.degree_single, hα']
        omega
      -- `f ≥ 0`, multiplied by `x^(2α')`.
      have happrox := hE.1 {f} (by simpa using hB) (g * g) (IsSumSq.mul_self g) (by
        rw [Finset.sum_singleton]
        have := totalDegree_mul g g
        omega)
      rw [Finset.prod_singleton, coeffNorm_monomial_mul, coeffNorm_monomial, abs_one,
        mul_one, Finset.prod_singleton] at happrox
      have hsplit : E (g * g * f) = b * E (g * g) - E (g * g * ∑ i, X i ^ 2) := by
        rw [hfr, mul_sub, mul_comm (g * g) (C b), map_sub, map_C_mul]
      have hgg : E (g * g) ≤ c ^ k := ih α' hα' (by omega)
      have hgg0 : 0 ≤ E (g * g) := E.map_mul_self_nonneg (by omega)
      have hbg : b * E (g * g) ≤ |b| * c ^ k :=
        (mul_le_mul_of_nonneg_right (le_abs_self b) hgg0).trans
          (mul_le_mul_of_nonneg_left hgg (abs_nonneg b))
      have hck : 1 ≤ c ^ k := one_le_pow₀ hc1
      have hη' : 0 ≤ η * coeffNorm (f) := mul_nonneg hη (coeffNorm_nonneg _)
      have hcc : c ^ k * c = c ^ k + |b| * c ^ k + c ^ k * (η * coeffNorm (f)) := by
        rw [hc]
        ring
      rw [pow_succ, hcc]
      linarith [mul_le_mul_of_nonneg_right hck hη']
  -- Every moment of degree at most `ℓ` is `𝔼[xᵅ xᵝ]` with `|α|, |β| ≤ ℓ / 2`.
  obtain ⟨α, hαm, hα⟩ := Finsupp.exists_le_degree_eq m _ (min_le_left m.degree (ℓ / 2))
  obtain ⟨β, rfl⟩ : ∃ β, m = α + β := ⟨m - α, (add_tsub_cancel_of_le hαm).symm⟩
  rw [_root_.map_add] at hm hα
  have hαd : α.degree ≤ ℓ / 2 := by omega
  have hβd : β.degree ≤ ℓ / 2 := by omega
  set u : MvPolynomial σ ℝ := monomial α 1
  set v : MvPolynomial σ ℝ := monomial β 1
  have hu := heven _ α rfl (by omega)
  have hv := heven _ β rfl (by omega)
  have hdeg : ∀ s : ℝ, 2 * (u + C s * v).totalDegree ≤ ℓ := fun s ↦ by
    have h₁ : (monomial α (1 : ℝ)).totalDegree ≤ ℓ / 2 := by
      rw [totalDegree_monomial_one]
      exact hαd
    have h₂ : (C s * monomial β (1 : ℝ)).totalDegree ≤ ℓ / 2 :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add, totalDegree_monomial_one]
        exact hβd)
    have := (totalDegree_add u (C s * v)).trans (max_le h₁ h₂)
    omega
  have hp := E.map_mul_self_nonneg (hdeg 1)
  have hn := E.map_mul_self_nonneg (hdeg (-1))
  have hexp : ∀ s : ℝ, (u + C s * v) * (u + C s * v) =
      u * u + C (2 * s) * (u * v) + C (s * s) * (v * v) := fun s ↦ by
    rw [map_mul, map_mul, map_ofNat]
    ring
  rw [hexp, map_add, map_add, map_C_mul, map_C_mul] at hp hn
  have hmon : monomial (α + β) (1 : ℝ) = u * v := by
    rw [monomial_mul_monomial, mul_one]
  have hcα : c ^ α.degree ≤ c ^ (ℓ / 2) := pow_le_pow_right₀ hc1 hαd
  have hcβ : c ^ β.degree ≤ c ^ (ℓ / 2) := pow_le_pow_right₀ hc1 hβd
  rw [hmon, abs_le]
  constructor <;> nlinarith

/-! ### Bounded values -/

/-- **Bounded values.** If `𝔼` satisfies up to `η` a system containing the explicit bound
`B - ∑ i, xᵢ² ≥ 0`, then `|𝔼 f| ≤ ‖f‖₁ c^(ℓ / 2)` for every `f` of degree at most `2 ⌊ℓ/2⌋`, where
`c = 1 + |B| + η ‖B - ∑ i, xᵢ²‖₂`.

No SoS source found; the proof of [Lau09, Proposition 6.2(ii)] bounds, for the moment relaxation
with the constraint `R² - ∑ xᵢ² ≥ 0` satisfied exactly, every moment of order at most `2t` by `|y_γ|
≤ R^{|γ|}`, which is sharper for exact satisfaction; here the constraint is satisfied up to `η`, and
values are bounded too. -/
theorem abs_apply_le [Fintype σ] (E : PseudoExpectation σ ℓ)
    {A : System σ} {η : ℝ} (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) {B : ℝ}
    (hB : (C B - ∑ i, X i ^ 2) ∈ A.ineq) {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 2 * (ℓ / 2)) :
    |E f| ≤ coeffNorm1 f * (1 + |B| +
      η * coeffNorm ((C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ))) ^ (ℓ / 2) := by
  rw [← coe_toLinearMap, apply_eq_sum_coeff_mul, coeffNorm1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (E.abs_apply_monomial_le hη hE hB ((le_totalDegree hm).trans hf)) (abs_nonneg _)

end PseudoExpectation

end SoS
