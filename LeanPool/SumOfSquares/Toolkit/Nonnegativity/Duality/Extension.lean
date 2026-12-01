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
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Extending a positive functional on forms to a pseudo-expectation on the sphere

Let `L` be a linear functional on polynomials in `v = (vᵢ)_{i ∈ ι}` with `L(p²) ≥ 0` for every
form `p` of degree `t`, and `s = ‖v‖²`.

* **Homogenization** (`SoS.Duality.homogenize t`): the linear map with `v^β ↦ v^β s^{t - |β|/2}`
  for even `|β|` and `v^β ↦ 0` for odd `|β|`. It fixes forms of degree `2t`, maps `1` to `s^t`
  and `r s` to the image of `r` when `deg r ≤ 2t - 2`. For `deg p ≤ t` it maps `p²` to
  `P² + ∑ᵢ (vᵢ R)²` with `P`, `vᵢ R` forms of degree `t`
  (`SoS.Duality.exists_homogenize_mul_self`): split `p` by the parity of the degrees of its
  monomials, homogenize the part of the parity of `t` to degree `t` (`P`) and the other part to
  degree `t - 1` (`R`); the products of the two parts have odd degree and vanish.
* **Extension** (`SoS.Duality.exists_pseudoExpectation`): if `L(s^t) > 0`, then
  `L ∘ homogenize / L(s^t)` is a degree-`2t` pseudo-expectation satisfying `s = 1`, equal to
  `L / L(s^t)` on forms of degree `2t`.
* **Positive functionals** (`SoS.Duality.nonneg_of_forall_pseudoExpectation`): if a form `f` of
  degree `2t` has `𝔼 f ≥ 0` for every such pseudo-expectation, then `L(f) ≥ 0`. If `L(s^t) = 0`,
  apply the extension to `L + δ ev_{e₁}` and let `δ → 0`.
* Every degree-`2t` pseudo-expectation on the sphere has `𝔼 s^t = 1`
  (`SoS.Duality.apply_sum_X_sq_pow`).
-/

@[expose] public section

namespace SoS

namespace Duality

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι]

/-! ### Homogenization -/

/-- The image `v^β ‖v‖^{2t - |β|}` of `v^β` under homogenization to degree `2t`, for even `|β|`;
`0` for odd `|β|`. -/
noncomputable def liftMonomial (t : ℕ) (β : ι →₀ ℕ) : MvPolynomial ι ℝ :=
  if β.degree % 2 = 0 then monomial β 1 * (∑ i, X i ^ 2) ^ (t - β.degree / 2) else 0

/-- Homogenization to degree `2t` modulo `‖v‖² = 1`: the linear map with
`v^β ↦ v^β ‖v‖^{2t - |β|}` for even `|β|` and `v^β ↦ 0` for odd `|β|`. -/
noncomputable def homogenize (t : ℕ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  (basisMonomials ι ℝ).constr ℝ (liftMonomial t)

/-- Homogenization maps `c v^β` to `c v^β ‖v‖^{2t - |β|}` for even `|β|` and to `0` for odd
`|β|`. -/
theorem homogenize_monomial (t : ℕ) (β : ι →₀ ℕ) (c : ℝ) :
    homogenize t (monomial β c) = C c * liftMonomial t β := by
  have h := (basisMonomials ι ℝ).constr_basis ℝ (liftMonomial t) β
  simp only [coe_basisMonomials] at h
  rw [show monomial β c = c • monomial β (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, homogenize, h, smul_eq_C_mul]

/-- Homogenization of `g = ∑_β g_β v^β` is `∑_β g_β` times the image of `v^β`. -/
theorem homogenize_eq_sum (t : ℕ) (g : MvPolynomial ι ℝ) :
    homogenize t g = ∑ β ∈ g.support, C (g.coeff β) * liftMonomial t β := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun β _ ↦ homogenize_monomial t β _

/-- Homogenization maps `1` to `‖v‖^{2t}`. -/
theorem homogenize_one (t : ℕ) : homogenize t (1 : MvPolynomial ι ℝ) = (∑ i, X i ^ 2) ^ t := by
  rw [← C_1, C_apply, homogenize_monomial]
  simp [liftMonomial]

/-- Homogenization fixes forms of degree `2t`. -/
theorem homogenize_of_isHomogeneous {t : ℕ} {g : MvPolynomial ι ℝ}
    (hg : g.IsHomogeneous (2 * t)) : homogenize t g = g := by
  rw [homogenize_eq_sum]
  conv_rhs => rw [g.as_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hdeg : β.degree = 2 * t := by
    by_contra h
    exact mem_support_iff.1 hβ (hg.coeff_eq_zero h)
  rw [liftMonomial, ite_eq_left (by omega), hdeg, show t - 2 * t / 2 = 0 by omega, pow_zero,
    mul_one, C_mul_monomial, mul_one]

/-- On polynomials of degree at most `2t`, homogenization to degree `2(r + t)` is `‖v‖^{2r}` times
homogenization to degree `2t`. -/
theorem homogenize_add_eq_sum_X_sq_pow_mul {t : ℕ} (r : ℕ) {g : MvPolynomial ι ℝ}
    (hg : g.totalDegree ≤ 2 * t) :
    homogenize (r + t) g = (∑ i, X i ^ 2) ^ r * homogenize t g := by
  rw [homogenize_eq_sum, homogenize_eq_sum, mul_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hβ' : β.degree ≤ 2 * t := (le_totalDegree hβ).trans hg
  unfold liftMonomial
  split_ifs
  · rw [show r + t - β.degree / 2 = r + (t - β.degree / 2) by omega, pow_add]
    ring
  · simp

private theorem sum_liftMonomial_add_single {t : ℕ} {β : ι →₀ ℕ} (hβ : β.degree + 2 ≤ 2 * t) :
    ∑ i, liftMonomial t (β + Finsupp.single i 2) = liftMonomial t β := by
  have hdeg : ∀ i, (β + Finsupp.single i 2).degree = β.degree + 2 := fun i ↦ by
    rw [map_add, Finsupp.degree_single]
  simp only [liftMonomial, hdeg]
  by_cases hev : β.degree % 2 = 0
  · rw [ite_eq_left hev]
    simp only [show (β.degree + 2) % 2 = 0 by omega, ite_true]
    have hm : ∀ i, (monomial (β + Finsupp.single i 2) (1 : ℝ)) = monomial β 1 * X i ^ 2 :=
      fun i ↦ by rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    simp only [hm]
    rw [show t - β.degree / 2 = (t - (β.degree + 2) / 2) + 1 by omega, pow_succ, ← sum_mul,
      ← mul_sum]
    ring
  · rw [ite_eq_right hev]
    exact sum_eq_zero fun i _ ↦ ite_eq_right (by omega)

/-- Homogenization maps `r ‖v‖²` to the image of `r` when `deg r ≤ 2t - 2`. -/
theorem homogenize_mul_sum_X_sq {t : ℕ} {r : MvPolynomial ι ℝ} (hr : r.totalDegree + 2 ≤ 2 * t) :
    homogenize t (r * ∑ i, X i ^ 2) = homogenize t r := by
  conv_lhs => rw [r.as_sum, sum_mul]
  rw [map_sum, homogenize_eq_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hβ' : β.degree + 2 ≤ 2 * t := by
    have : β.degree ≤ r.totalDegree := le_totalDegree hβ
    omega
  rw [mul_sum, map_sum]
  simp_rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, homogenize_monomial, ← mul_sum,
    sum_liftMonomial_add_single hβ']

/-! ### Squares -/

/-- `v^α ‖v‖^{t - |α|}` when `|α| ≡ t (mod 2)`, else `0`. -/
private noncomputable def evenPart (t : ℕ) (α : ι →₀ ℕ) : MvPolynomial ι ℝ :=
  if α.degree % 2 = t % 2 then monomial α 1 * (∑ i, X i ^ 2) ^ ((t - α.degree) / 2) else 0

/-- `v^α ‖v‖^{t - 1 - |α|}` when `|α| ≢ t (mod 2)`, else `0`. -/
private noncomputable def oddPart (t : ℕ) (α : ι →₀ ℕ) : MvPolynomial ι ℝ :=
  if α.degree % 2 = t % 2 then 0 else monomial α 1 * (∑ i, X i ^ 2) ^ ((t - 1 - α.degree) / 2)

private theorem isHomogeneous_evenPart {t : ℕ} {α : ι →₀ ℕ} (hα : α.degree ≤ t) :
    (evenPart t α).IsHomogeneous t := by
  unfold evenPart
  split_ifs with h
  · have := (isHomogeneous_monomial (d := α) (1 : ℝ) rfl).mul
      (isHomogeneous_sum_X_sq.pow ((t - α.degree) / 2))
    rwa [show α.degree + 2 * ((t - α.degree) / 2) = t by omega] at this
  · exact isHomogeneous_zero _ _ _

private theorem isHomogeneous_X_mul_oddPart {t : ℕ} {α : ι →₀ ℕ} (hα : α.degree ≤ t) (i : ι) :
    (X i * oddPart t α).IsHomogeneous t := by
  unfold oddPart
  split_ifs with h
  · rw [mul_zero]
    exact isHomogeneous_zero _ _ _
  · have := (isHomogeneous_X ℝ i).mul ((isHomogeneous_monomial (d := α) (1 : ℝ) rfl).mul
      (isHomogeneous_sum_X_sq.pow ((t - 1 - α.degree) / 2)))
    rwa [show 1 + (α.degree + 2 * ((t - 1 - α.degree) / 2)) = t by omega] at this

/-- Homogenization of a product of monomials of degree at most `t`, by the parities of their
degrees. -/
private theorem liftMonomial_add {t : ℕ} {α α' : ι →₀ ℕ} (hα : α.degree ≤ t)
    (hα' : α'.degree ≤ t) :
    liftMonomial t (α + α') =
      evenPart t α * evenPart t α' + (∑ i, X i ^ 2) * (oddPart t α * oddPart t α') := by
  have hdeg : (α + α').degree = α.degree + α'.degree := map_add _ _ _
  have hm : monomial (α + α') (1 : ℝ) = monomial α 1 * monomial α' 1 := by
    rw [monomial_mul_monomial, mul_one]
  simp only [liftMonomial, evenPart, oddPart, hdeg]
  by_cases h1 : α.degree % 2 = t % 2 <;> by_cases h2 : α'.degree % 2 = t % 2
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2,
      show t - (α.degree + α'.degree) / 2 = (t - α.degree) / 2 + (t - α'.degree) / 2 by omega,
      pow_add, hm]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    ring
  · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h1,
      ite_eq_right h2, show t - (α.degree + α'.degree) / 2 =
        (t - 1 - α.degree) / 2 + (t - 1 - α'.degree) / 2 + 1 by omega, pow_succ, pow_add, hm]
    ring

/-- Homogenization maps `p²`, for `deg p ≤ t`, to `P² + ∑ᵢ (vᵢ R)²` with `P` and every `vᵢ R`
forms of degree `t`. -/
theorem exists_homogenize_mul_self {t : ℕ} {g : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ t) :
    ∃ P R : MvPolynomial ι ℝ, P.IsHomogeneous t ∧ (∀ i, (X i * R).IsHomogeneous t) ∧
      homogenize t (g * g) = P * P + ∑ i, (X i * R) * (X i * R) := by
  have hdeg : ∀ α ∈ g.support, α.degree ≤ t := fun α hα ↦ (le_totalDegree hα).trans hg
  set P := ∑ α ∈ g.support, C (g.coeff α) * evenPart t α
  set R := ∑ α ∈ g.support, C (g.coeff α) * oddPart t α
  refine ⟨P, R, IsHomogeneous.sum _ _ _ fun α hα ↦ (isHomogeneous_evenPart (hdeg α hα)).C_mul _,
    fun i ↦ ?_, ?_⟩
  · rw [mul_sum]
    refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    rw [mul_left_comm]
    exact (isHomogeneous_X_mul_oddPart (hdeg α hα) i).C_mul _
  have hgg : g * g = ∑ α ∈ g.support, ∑ α' ∈ g.support,
      monomial (α + α') (g.coeff α * g.coeff α') := by
    conv_lhs => rw [g.as_sum]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hsq : ∑ i, (X i * R) * (X i * R) = (∑ i, X i ^ 2) * (R * R) := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  have hrhs : P * P + (∑ i, X i ^ 2) * (R * R) = ∑ α ∈ g.support, ∑ α' ∈ g.support,
      (C (g.coeff α) * evenPart t α * (C (g.coeff α') * evenPart t α') +
        (∑ i, X i ^ 2) * (C (g.coeff α) * oddPart t α * (C (g.coeff α') * oddPart t α'))) := by
    simp only [P, R]
    rw [sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun α _ ↦ by rw [mul_sum, ← sum_add_distrib]
  rw [hsq, hgg, hrhs, map_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun α' hα' ↦ ?_
  rw [homogenize_monomial, liftMonomial_add (hdeg α hα) (hdeg α' hα'), map_mul]
  ring

/-! ### The extension -/

/-- **Extension to the sphere**: a linear functional `L` with `L(p²) ≥ 0` for every form `p` of
degree `t` and `L(‖v‖^{2t}) > 0` gives a degree-`2t` pseudo-expectation satisfying `‖v‖² = 1`
that is `L / L(‖v‖^{2t})` on forms of degree `2t`. -/
theorem exists_pseudoExpectation [Nonempty ι] {t : ℕ} (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ p : MvPolynomial ι ℝ, p.IsHomogeneous t → 0 ≤ L (p * p))
    (hpos : 0 < L ((∑ i, X i ^ 2) ^ t)) :
    ∃ E : PseudoExpectation ι (2 * t), E.Satisfies (System.eqs {∑ i, X i ^ 2 - 1}) ∧
      ∀ g : MvPolynomial ι ℝ, g.IsHomogeneous (2 * t) →
        E g = L g / L ((∑ i, X i ^ 2) ^ t) := by
  set m := L ((∑ i, X i ^ 2) ^ t)
  set Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ := m⁻¹ • (L ∘ₗ homogenize t)
  have hΛ : ∀ g, Λ g = L (homogenize t g) / m := fun g ↦ by
    simp [Λ, div_eq_inv_mul]
  have hpsd : IsPosSemidef Λ (2 * t) := fun g hg ↦ by
    obtain ⟨P, R, hP, hR, he⟩ := exists_homogenize_mul_self (t := t) (g := g) (by omega)
    rw [hΛ, he, map_add, map_sum]
    exact div_nonneg (add_nonneg (hL P hP) (sum_nonneg fun i _ ↦ hL _ (hR i))) hpos.le
  refine ⟨⟨Λ, by rw [hΛ, homogenize_one, div_self hpos.ne'], hpsd⟩, ⟨fun S hS s hs hdeg ↦ ?_,
    fun h hh r hr ↦ ?_⟩, fun g hg ↦ ?_⟩
  · obtain rfl : S = ∅ := by simpa using hS
    simpa using hpsd.nonneg_of_isSumSq hs (by simpa using hdeg)
  · obtain rfl : h = ∑ i, X i ^ 2 - 1 := hh
    have h2 := totalDegree_sum_X_sq_sub_one (σ := ι) (R := ℝ)
    rw [PseudoExpectation.coe_mk, hΛ, mul_sub, mul_one, map_sub,
      homogenize_mul_sum_X_sq (by omega), sub_self, map_zero, zero_div]
  · rw [PseudoExpectation.coe_mk, hΛ, homogenize_of_isHomogeneous hg]

/-- **Positive functionals on forms**: if a form `f` of degree `2t` has `𝔼 f ≥ 0` for every
degree-`2t` pseudo-expectation satisfying `‖v‖² = 1`, then `L f ≥ 0` for every linear functional
`L` with `L(p²) ≥ 0` for all forms `p` of degree `t`. -/
theorem nonneg_of_forall_pseudoExpectation [Nonempty ι] {t : ℕ} {f : MvPolynomial ι ℝ}
    (hf : f.IsHomogeneous (2 * t))
    (h : ∀ E : PseudoExpectation ι (2 * t), E.Satisfies (System.eqs {∑ i, X i ^ 2 - 1}) →
      0 ≤ E f)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ p : MvPolynomial ι ℝ, p.IsHomogeneous t → 0 ≤ L (p * p)) : 0 ≤ L f := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set x₀ : ι → ℝ := Pi.single i₀ 1
  have hs₀ : eval x₀ ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) = 1 := by
    simp [x₀, Pi.single_apply]
  have hst : 0 ≤ L ((∑ i, X i ^ 2) ^ t) := by
    obtain ⟨P, R, hP, hR, he⟩ :=
      exists_homogenize_mul_self (t := t) (g := (1 : MvPolynomial ι ℝ)) (by simp)
    rw [one_mul, homogenize_one] at he
    rw [he, map_add, map_sum]
    exact add_nonneg (hL P hP) (sum_nonneg fun i _ ↦ hL _ (hR i))
  have key : ∀ δ : ℝ, 0 < δ → 0 ≤ L f + δ * eval x₀ f := fun δ hδ ↦ by
    set L' := L + δ • (aeval x₀ : MvPolynomial ι ℝ →ₐ[ℝ] ℝ).toLinearMap
    have hL'_apply : ∀ p, L' p = L p + δ * eval x₀ p := fun p ↦ by
      simp [L']
    have hL' : ∀ p, p.IsHomogeneous t → 0 ≤ L' (p * p) := fun p hp ↦ by
      rw [hL'_apply, eval_mul]
      exact add_nonneg (hL p hp) (mul_nonneg hδ.le (mul_self_nonneg _))
    have hpos : 0 < L' ((∑ i, X i ^ 2) ^ t) := by
      rw [hL'_apply, hs₀]
      linarith
    obtain ⟨E, hE, hEg⟩ := exists_pseudoExpectation L' hL' hpos
    have h0 := h E hE
    rw [hEg f hf] at h0
    rw [← hL'_apply]
    exact (div_nonneg_iff.1 h0).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hpos)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc : 0 < |eval x₀ f| + 1 := by positivity
  have h1 := key (ε / (|eval x₀ f| + 1)) (by positivity)
  have h2 : ε / (|eval x₀ f| + 1) * eval x₀ f ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [le_abs_self (eval x₀ f), abs_nonneg (eval x₀ f)]
  linarith

/-- A degree-`2t` pseudo-expectation satisfying `‖v‖² = 1` has `𝔼 ‖v‖^{2t} = 1`. -/
theorem apply_sum_X_sq_pow {t : ℕ} {E : PseudoExpectation ι (2 * t)}
    (hE : E.Satisfies (System.eqs {∑ i, X i ^ 2 - 1})) : E ((∑ i, X i ^ 2) ^ t) = 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hdeg : (∑ j ∈ range t, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ j).totalDegree +
      (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ 2 * t := by
    have h1 : (∑ j ∈ range t, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ j).totalDegree ≤ 2 * (t - 1) :=
      totalDegree_finsetSum_le fun j hj ↦ (isHomogeneous_sum_X_sq.pow j).totalDegree_le.trans
        (by have := mem_range.1 hj; omega)
    have h2 := totalDegree_sum_X_sq_sub_one_le (σ := ι) (R := ℝ)
    omega
  have h0 := hE.2 _ (Set.mem_singleton _) _ hdeg
  rwa [geom_sum_mul, map_sub, PseudoExpectation.map_one, sub_eq_zero] at h0

end Duality

end SoS
