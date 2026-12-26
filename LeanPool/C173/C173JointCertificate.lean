/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The joint interaction and field certificate for C173, Eqs. (16) and (17). -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace C173

variable {ι : Type*} [Fintype ι]

/-- The degree-four signature, with coefficient `g i * K i j` on `x i ^ 3 * x j`. -/
noncomputable def quarticSignature (g : ι → ℝ) (K : ι → ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, ∑ j, monomial (Finsupp.single i 3 + Finsupp.single j 1) (g i * K i j)

/-- The degree-three signature for the field. -/
noncomputable def fieldSignature (g h : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, monomial (Finsupp.single i 3) (g i * h i)

/-- Evaluation of the degree-four signature in the coordinates of Eq. (16). -/
theorem eval_quarticSignature (g : ι → ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) :
    eval x (quarticSignature g K) = ∑ i, ∑ j, (g i * K i j) * x i ^ 3 * x j := by
  have hterm (i j : ι) : monomial (Finsupp.single i 3 + Finsupp.single j 1) (g i * K i j) =
      C (g i * K i j) * X i ^ 3 * X j := by
    rw [C_mul_X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  simp only [quarticSignature, hterm, map_sum, map_mul, map_pow, eval_C, eval_X]

/-- Evaluation of the degree-three signature in the coordinates of Eq. (16). -/
theorem eval_fieldSignature (g h x : ι → ℝ) :
    eval x (fieldSignature g h) = ∑ i, (g i * h i) * x i ^ 3 := by
  simp only [fieldSignature, ← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, eval_C, eval_X]

omit [Fintype ι] in
private theorem quartic_exponents_eq_iff (i j k l : ι) :
    Finsupp.single k 3 + Finsupp.single l 1 = Finsupp.single i 3 + Finsupp.single j 1 ↔
      k = i ∧ l = j := by
  classical
  constructor
  · intro heq
    have hki : k = i := by
      by_contra h
      have he := DFunLike.congr_fun heq i
      simp only [add_apply, Finsupp.single_eq_of_ne' h, Finsupp.single_eq_same,
        zero_add] at he
      have hl : (Finsupp.single l 1 : ι →₀ ℕ) i ≤ 1 := by
        rw [Finsupp.single_apply]
        split <;> omega
      omega
    subst k
    refine ⟨rfl, (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp ?_⟩
    exact add_left_cancel heq
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coeff_quarticSignature (g : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) :
    (quarticSignature g K).coeff (Finsupp.single i 3 + Finsupp.single j 1) =
      g i * K i j := by
  classical
  simp only [quarticSignature, coeff_sum, coeff_monomial, quartic_exponents_eq_iff, ite_and]
  calc
    _ = ∑ k, if k = i then g k * K k j else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp
      · have hki : ¬i = k := Ne.symm hk
        simp [hk, hki]
    _ = _ := by simp

private theorem coeff_fieldSignature (g h : ι → ℝ) (i : ι) :
    (fieldSignature g h).coeff (Finsupp.single i 3) = g i * h i := by
  classical
  simp only [fieldSignature, coeff_sum, coeff_monomial,
    Finsupp.single_left_inj (by decide : (3 : ℕ) ≠ 0)]
  simp

/-- All relabelings that preserve the recovered quartic strengths. -/
noncomputable def strengthPermutations (g : ι → ℝ) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter fun σ ↦ ∀ i, g (σ i) = g i

private theorem mem_strengthPermutations (g : ι → ℝ) (σ : Equiv.Perm ι) :
    σ ∈ strengthPermutations g ↔ ∀ i, g (σ i) = g i := by
  classical
  simp only [strengthPermutations, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equation (17) after substitution of the two target signatures. Each factor
uses one common relabeling of the source matrix and field, preserving `g`. -/
noncomputable def jointCertificate (g h h' : ι → ℝ) (K K' : ι → ι → ℝ) :
    MvPolynomial ι ℝ :=
  ∏ σ ∈ strengthPermutations g,
    ((quarticSignature g K' - quarticSignature g (fun i j ↦ K (σ i) (σ j))) ^ 2 +
      (fieldSignature g h' - fieldSignature g (fun i ↦ h (σ i))) ^ 2)

/-- The parameter relabeling in the polynomial representation agrees with
the coordinate-permutation product in Eq. (17). -/
theorem eval_jointCertificate (g h h' : ι → ℝ) (K K' : ι → ι → ℝ) (x : ι → ℝ) :
    eval x (jointCertificate g h h' K K') =
      ∏ σ ∈ strengthPermutations g,
        ((eval x (quarticSignature g K') -
          eval (fun i ↦ x (σ.symm i)) (quarticSignature g K)) ^ 2 +
        (eval x (fieldSignature g h') -
          eval (fun i ↦ x (σ.symm i)) (fieldSignature g h)) ^ 2) := by
  rw [jointCertificate, eval_prod]
  apply Finset.prod_congr rfl
  intro σ hσ
  have hgσ := (mem_strengthPermutations g σ).mp hσ
  have hK : eval x (quarticSignature g (fun i j ↦ K (σ i) (σ j))) =
      eval (fun i ↦ x (σ.symm i)) (quarticSignature g K) := by
    simp only [eval_quarticSignature]
    refine Fintype.sum_equiv σ _ _ (fun i ↦ ?_)
    refine Fintype.sum_equiv σ _ _ (fun j ↦ ?_)
    rw [σ.symm_apply_apply, σ.symm_apply_apply, hgσ i]
  have hh : eval x (fieldSignature g (fun i ↦ h (σ i))) =
      eval (fun i ↦ x (σ.symm i)) (fieldSignature g h) := by
    simp only [eval_fieldSignature]
    refine Fintype.sum_equiv σ _ _ (fun i ↦ ?_)
    rw [σ.symm_apply_apply, hgσ i]
  simp only [map_add, map_pow, map_sub, hK, hh]

omit [Fintype ι] in
private theorem squares_eq_zero {p q : MvPolynomial ι ℝ} (h : p ^ 2 + q ^ 2 = 0) :
    p = 0 ∧ q = 0 := by
  have hz x : eval x p = 0 ∧ eval x q = 0 := by
    apply sq_add_sq_eq_zero.mp
    simpa only [map_add, map_pow, map_zero] using congrArg (eval x) h
  exact ⟨MvPolynomial.funext fun x ↦ (hz x).1.trans (map_zero _).symm,
    MvPolynomial.funext fun x ↦ (hz x).2.trans (map_zero _).symm⟩

/-- The joint polynomial vanishes identically exactly when one strength-preserving
permutation aligns both the interaction matrix and the field. -/
theorem jointCertificate_eq_zero_iff (g h h' : ι → ℝ) (K K' : ι → ι → ℝ)
    (hg : ∀ i, g i ≠ 0) :
    jointCertificate g h h' K K' = 0 ↔
      ∃ σ : Equiv.Perm ι, (∀ i, g (σ i) = g i) ∧
        (∀ i j, K' i j = K (σ i) (σ j)) ∧ (∀ i, h' i = h (σ i)) := by
  classical
  rw [jointCertificate, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨σ, hσ, hzero⟩
    obtain ⟨h4, h3⟩ := squares_eq_zero hzero
    refine ⟨σ, (mem_strengthPermutations g σ).mp hσ, ?_, ?_⟩
    · intro i j
      have hc := congrArg (fun p : MvPolynomial ι ℝ ↦
        p.coeff (Finsupp.single i 3 + Finsupp.single j 1)) (sub_eq_zero.mp h4)
      simp only [coeff_quarticSignature] at hc
      exact mul_left_cancel₀ (hg i) hc
    · intro i
      have hc := congrArg (fun p : MvPolynomial ι ℝ ↦ p.coeff (Finsupp.single i 3))
        (sub_eq_zero.mp h3)
      simp only [coeff_fieldSignature] at hc
      exact mul_left_cancel₀ (hg i) hc
  · rintro ⟨σ, hgσ, hKσ, hhσ⟩
    refine ⟨σ, (mem_strengthPermutations g σ).mpr hgσ, ?_⟩
    have hK : K' = fun i j ↦ K (σ i) (σ j) := by
      funext i j
      exact hKσ i j
    have hh : h' = fun i ↦ h (σ i) := funext hhσ
    rw [hK, hh, sub_self, sub_self]
    simp

omit [Fintype ι] in
private theorem continuous_poly_eval (p : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ ↦ eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using continuous_const (y := a)
  | add p q hp hq =>
    simpa only [Function.comp_def, map_add] using continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    simpa only [Function.comp_def, map_mul, eval_X] using
      continuous_mul.comp (hp.prodMk (continuous_apply i))

/-- A zero squared-certificate expectation under a full-support measure forces the
same common relabeling. Full support is used to promote a.e. equality to equality
everywhere. The target Gibbs law supplies this property and polynomial integrability. -/
theorem jointCertificate_integral_zero_iff (g h h' : ι → ℝ) (K K' : ι → ι → ℝ)
    (hg : ∀ i, g i ≠ 0) (μ : Measure (ι → ℝ)) [μ.IsOpenPosMeasure]
    (hint : Integrable (fun x ↦ (eval x (jointCertificate g h h' K K')) ^ 2) μ) :
    (∫ x, (eval x (jointCertificate g h h' K K')) ^ 2 ∂μ) = 0 ↔
      ∃ σ : Equiv.Perm ι, (∀ i, g (σ i) = g i) ∧
        (∀ i j, K' i j = K (σ i) (σ j)) ∧ (∀ i, h' i = h (σ i)) := by
  let p := jointCertificate g h h' K K'
  rw [← jointCertificate_eq_zero_iff g h h' K K' hg]
  constructor
  · intro hzero
    have ha : (fun x ↦ (eval x p) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
    have hpoint := μ.eq_of_ae_eq ha ((continuous_poly_eval p).pow 2) continuous_const
    apply MvPolynomial.funext
    intro x
    have hx : eval x p ^ 2 = 0 := congrFun hpoint x
    rw [map_zero]
    exact eq_zero_of_pow_eq_zero hx
  · intro hzero
    simp only [hzero, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]

end C173

end
