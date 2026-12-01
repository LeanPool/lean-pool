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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral

/-!
# Tensor powers and kernels on them

For `x ∈ ℝ^ι` and `t ∈ ℕ`, the tensor power `x^{⊗t}` has entries `(x^{⊗t})_l = ∏ⱼ x_{lⱼ}` for
`l : Fin t → ι` (`SoS.Subgaussian.tens`), and `⟨x^{⊗t}, y^{⊗t}⟩ = ⟨x, y⟩^t`. For indeterminates `v`,
the entries `v^{⊗t}_l` are monomials (`SoS.Subgaussian.tensPoly`), and a real kernel `K` on
`Fin t → ι` gives the form `∑_{l, l'} K l l' v^{⊗t}_l v^{⊗t}_{l'}` of degree `2t`
(`SoS.Subgaussian.kernelPoly`), a sum of squares when `K` is symmetric and its quadratic form
`e ↦ ∑_{l, l'} K l l' e_l e_{l'}` (`SoS.Subgaussian.qf`) is nonnegative
(`SoS.Subgaussian.isSumSq_kernelPoly`).

* `SoS.Subgaussian.momentExpect_pairing_pow_eq_kernelPoly`: for a finite measure `μ` with
  `∫ ‖x‖^{2t} dμ < ∞`, `E_μ ⟨v, x⟩^{2t}` is the form of the kernel `∫ x^{⊗t}_l x^{⊗t}_{l'} dμ`,
  whose quadratic form is `e ↦ ∫ ⟨x^{⊗t}, e⟩² dμ` (`SoS.Subgaussian.qf_integral`).
-/

@[expose] public section

namespace SoS

namespace Subgaussian

open MvPolynomial MeasureTheory Finset

variable {ι : Type*} [Fintype ι]

/-- The tensor power: `(x^{⊗t})_l = ∏ⱼ x_{lⱼ}` for `l : Fin t → ι`. -/
def tens (t : ℕ) (x : ι → ℝ) (l : Fin t → ι) : ℝ := ∏ j, x (l j)

/-- The tensor power of the indeterminates: `(v^{⊗t})_l = ∏ⱼ v_{lⱼ}`. -/
noncomputable def tensPoly (t : ℕ) (l : Fin t → ι) : MvPolynomial ι ℝ := ∏ j, X (l j)

/-- The form `∑_{l, l'} K l l' v^{⊗t}_l v^{⊗t}_{l'}` of a kernel `K` on `Fin t → ι`. -/
noncomputable def kernelPoly (t : ℕ) (K : (Fin t → ι) → (Fin t → ι) → ℝ) : MvPolynomial ι ℝ :=
  ∑ l, ∑ l', C (K l l') * (tensPoly t l * tensPoly t l')

/-- The quadratic form `∑_{a, b} K a b e_a e_b` of a kernel. -/
def qf {α : Type*} [Fintype α] (K : α → α → ℝ) (e : α → ℝ) : ℝ :=
  ∑ a, ∑ b, K a b * (e a * e b)

/-! ### Tensor powers -/

/-- `⟨x^{⊗t}, y^{⊗t}⟩ = ⟨x, y⟩^t`. -/
theorem sum_tens_mul_tens (t : ℕ) (x y : ι → ℝ) :
    ∑ l, tens t x l * tens t y l = (∑ i, x i * y i) ^ t := by
  simp only [Fintype.sum_pow, tens, ← prod_mul_distrib]

/-- `‖x^{⊗t}‖² = ‖x‖^{2t}`. -/
theorem sum_tens_sq (t : ℕ) (x : ι → ℝ) : ∑ l, tens t x l ^ 2 = (∑ i, x i ^ 2) ^ t := by
  simpa only [sq] using sum_tens_mul_tens t x x

/-- `|x^{⊗t}_l x^{⊗t}_{l'}| ≤ ‖x‖^{2t}`. -/
theorem abs_tens_mul_tens_le (t : ℕ) (x : ι → ℝ) (l l' : Fin t → ι) :
    |tens t x l * tens t x l'| ≤ (∑ i, x i ^ 2) ^ t := by
  have h : ∀ m, tens t x m ^ 2 ≤ (∑ i, x i ^ 2) ^ t := fun m ↦
    (single_le_sum (f := fun m ↦ tens t x m ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ m)).trans_eq
      (sum_tens_sq t x)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq ((∑ i, x i ^ 2) ^ t)]
  exact mul_le_mul (h l) (h l') (sq_nonneg _) (by positivity)

omit [Fintype ι] in
/-- The entries of `x^{⊗t}` are continuous in `x`. -/
theorem continuous_tens (t : ℕ) (l : Fin t → ι) : Continuous fun x : ι → ℝ ↦ tens t x l :=
  continuous_finsetProd _ fun j _ ↦ continuous_apply (l j)

/-- The entries of `x^{⊗t} ⊗ x^{⊗t}` are integrable when `∫ ‖x‖^{2t} dμ < ∞`. -/
theorem integrable_tens_mul_tens {μ : Measure (ι → ℝ)} {t : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) μ) (l l' : Fin t → ι) :
    Integrable (fun x ↦ tens t x l * tens t x l') μ :=
  hint.mono' ((continuous_tens t l).mul (continuous_tens t l')).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (abs_tens_mul_tens_le t x l l'))

/-- `⟨v^{⊗t}, x^{⊗t}⟩ = ⟨v, x⟩^t` for indeterminates `v`. -/
theorem sum_tensPoly_mul_C_tens (t : ℕ) (x : ι → ℝ) :
    ∑ l, tensPoly t l * C (tens t x l) = (∑ i, C (x i) * X i) ^ t := by
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [tensPoly, tens, map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ ↦ mul_comm _ _

/-- `‖v^{⊗t}‖² = ‖v‖^{2t}` for indeterminates `v`. -/
theorem sum_tensPoly_mul_tensPoly (t : ℕ) :
    ∑ l, tensPoly t l * tensPoly t l = (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t := by
  simp only [Fintype.sum_pow, tensPoly, ← prod_mul_distrib, sq]

omit [Fintype ι] in
/-- `v^{⊗t}_l` at a real point `v` is `(v^{⊗t})_l`. -/
theorem eval_tensPoly (t : ℕ) (v : ι → ℝ) (l : Fin t → ι) :
    eval v (tensPoly t l) = tens t v l := by
  simp [tensPoly, tens]

/-! ### Kernels -/

section Kernel

variable {α : Type*} [Fintype α]

/-- The quadratic form is linear in the kernel. -/
theorem qf_sub (K K' : α → α → ℝ) (e : α → ℝ) :
    qf (fun a b ↦ K a b - K' a b) e = qf K e - qf K' e := by
  simp only [qf, sub_mul, sum_sub_distrib]

/-- The quadratic form of `c δ` is `c ‖e‖²`. -/
theorem qf_const_mul_delta [DecidableEq α] (c : ℝ) (e : α → ℝ) :
    qf (fun a b ↦ c * if a = b then 1 else 0) e = c * ∑ a, e a ^ 2 := by
  simp [qf, ite_mul, sq, mul_sum]

/-- The quadratic form of the kernel `∫ F_a F_b dρ` is `e ↦ ∫ (∑ₐ F_a e_a)² dρ`. -/
theorem qf_integral {β : Type*} [MeasurableSpace β] (ρ : Measure β) (F : α → β → ℝ)
    (hF : ∀ a b, Integrable (fun x ↦ F a x * F b x) ρ) (e : α → ℝ) :
    qf (fun a b ↦ ∫ x, F a x * F b x ∂ρ) e = ∫ x, (∑ a, F a x * e a) ^ 2 ∂ρ := by
  have hi : ∀ a b, Integrable (fun x ↦ F a x * e a * (F b x * e b)) ρ := fun a b ↦
    ((hF a b).mul_const (e a * e b)).congr (ae_of_all _ fun x ↦ by ring)
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b, qf]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hi a b]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

end Kernel

/-- A symmetric kernel with a nonnegative quadratic form gives a sum of squares. -/
theorem isSumSq_kernelPoly (t : ℕ) {K : (Fin t → ι) → (Fin t → ι) → ℝ}
    (hK : ∀ l l', K l l' = K l' l) (hpos : ∀ e, 0 ≤ qf K e) : IsSumSq (kernelPoly t K) :=
  isSumSq_kernel hK hpos (tensPoly t)

omit [Fintype ι] in
/-- `v^{⊗t}_l` is a monomial of degree `t`. -/
theorem isHomogeneous_tensPoly (t : ℕ) (l : Fin t → ι) : (tensPoly t l).IsHomogeneous t := by
  simpa [tensPoly] using IsHomogeneous.prod univ (fun j ↦ (X (l j) : MvPolynomial ι ℝ)) (fun _ ↦ 1)
    fun j _ ↦ isHomogeneous_X ℝ (l j)

/-- The form of a kernel is homogeneous of degree `2t`. -/
theorem isHomogeneous_kernelPoly (t : ℕ) (K : (Fin t → ι) → (Fin t → ι) → ℝ) :
    (kernelPoly t K).IsHomogeneous (2 * t) :=
  IsHomogeneous.sum _ _ _ fun l _ ↦ IsHomogeneous.sum _ _ _ fun l' _ ↦ by
    simpa [two_mul] using
      ((isHomogeneous_tensPoly t l).mul (isHomogeneous_tensPoly t l')).C_mul (K l l')

/-- The form is linear in the kernel. -/
theorem kernelPoly_sub (t : ℕ) (K K' : (Fin t → ι) → (Fin t → ι) → ℝ) :
    kernelPoly t (fun l l' ↦ K l l' - K' l l') = kernelPoly t K - kernelPoly t K' := by
  simp only [kernelPoly, map_sub, sub_mul, sum_sub_distrib]

/-- The form of `c δ` is `c ‖v‖^{2t}`. -/
theorem kernelPoly_const_mul_delta [DecidableEq ι] (t : ℕ) (c : ℝ) :
    kernelPoly t (fun l l' ↦ c * if l = l' then 1 else 0) =
      C c * (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t := by
  simp only [kernelPoly, ← sum_tensPoly_mul_tensPoly, mul_sum, mul_ite, mul_one, mul_zero,
    apply_ite C, map_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- The form at a real point `v` is the quadratic form at `v^{⊗t}`. -/
theorem eval_kernelPoly (t : ℕ) (K : (Fin t → ι) → (Fin t → ι) → ℝ) (v : ι → ℝ) :
    eval v (kernelPoly t K) = qf K (tens t v) := by
  simp [kernelPoly, qf, eval_tensPoly]

/-- **Moments as a kernel**: `E_μ ⟨v, x⟩^{2t}` is the form of the kernel
`∫ x^{⊗t}_l x^{⊗t}_{l'} dμ`, for a finite measure with `∫ ‖x‖^{2t} dμ < ∞`. -/
theorem momentExpect_pairing_pow_eq_kernelPoly {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {t : ℕ} (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ t) μ) :
    momentExpect (measureMoment μ) (pairing ^ (2 * t)) =
      kernelPoly t fun l l' ↦ ∫ x, tens t x l * tens t x l' ∂μ := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [eval_momentExpect_measureMoment_pairing_pow le_rfl hint, eval_kernelPoly,
    qf_integral μ (fun l x ↦ tens t x l) (integrable_tens_mul_tens hint)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [sum_tens_mul_tens, ← pow_mul, mul_comm t 2, mul_comm (x _)]

end Subgaussian

end SoS
