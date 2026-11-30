/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PhysicalProfileSupremum

/-! DRE41 §2.5: the classical binary label pair tensored with the actual
fixed repeated helper. Direct diagonal CFC computations retain the supported
singular comparison and the singular x=0 reference. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
namespace C149.DRE44.ExactDomainProduct
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.DRE44.PhysicalProfileSupremum C149.TwoEigenvalueGeometricWrapper
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Literal binary-label product with a diagonal helper. -/
def labelProduct (w : H → ℝ) (r : ℝ) : Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  realDiagonal (fun z => (if z.1 = 0 then r else 1-r) * w z.2)

omit [Fintype H] in
lemma labelProduct_posSemidef (w : H → ℝ) (hw : ∀ i, 0 ≤ w i)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) : (labelProduct w r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (((if i.1 = 0 then r else 1-r) * w i.2 : ℝ) : ℂ)
  apply Complex.zero_le_real.mpr
  exact mul_nonneg (by split_ifs <;> linarith) (hw _)

omit [Fintype H] in
lemma labelProduct_helperMarginal (w : H → ℝ) (r : ℝ) :
    helperMarginal (labelProduct w r) = realDiagonal w := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [helperMarginal, labelProduct, realDiagonal, Fin.sum_univ_two]
    ring
  · simp [helperMarginal, labelProduct, realDiagonal, hij]

/-- Algebraic diagonal CFC identity; ordinary finite entropy additionally needs
support, which is proved separately for the actual product pair below. -/
lemma quantumRelEntropy_diagonal_totalized (v w : H → ℝ) :
    quantumRelEntropy (realDiagonal v) (realDiagonal w) =
      ∑ i, v i * (Real.log (v i) - Real.log (w i)) := by
  unfold quantumRelEntropy matrixLog
  rw [cfc_realDiagonal, cfc_realDiagonal]
  simp only [realDiagonal, diagonal_sub, diagonal_mul_diagonal,
    C003B.PositiveTrace.rTr, Matrix.trace_diagonal, Complex.re_sum,
    Function.comp_apply, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma labelProduct_relativeEntropy (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (x : ℝ) :
    quantumRelEntropy (labelProduct w 1) (labelProduct w (Real.exp (-x))) = x := by
  rw [labelProduct, labelProduct, quantumRelEntropy_diagonal_totalized,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ↓reduceIte, one_mul, sub_self, zero_mul,
    Real.log_zero, Fin.isValue, one_ne_zero]
  have hterm (i : H) : w i * (Real.log (w i) - Real.log (Real.exp (-x) * w i)) = x * w i := by
    rw [Real.log_mul (Real.exp_ne_zero _) (hw i).ne', Real.log_exp]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, hsum]
  simp

omit [Fintype H] in
lemma labelProduct_posDef (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : (labelProduct w r).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  change 0 < (((if i.1 = 0 then r else 1-r) * w i.2 : ℝ) : ℂ)
  apply Complex.zero_lt_real.mpr
  exact mul_pos (by split_ifs <;> linarith) (hw _)

/-- The x=0 pair is singular but supported; positive x has a faithful reference.
The comparison remains singular in both cases. -/
lemma labelProduct_supported (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (x : ℝ) (hx : 0 ≤ x)
    (hS : (labelProduct w (Real.exp (-x))).PosSemidef) :
    KernelSupported (labelProduct w 1) (labelProduct w (Real.exp (-x))) hS := by
  by_cases hx0 : x = 0
  · apply C003B.TracialAllState.kernelSupported_of_le_smul
      (labelProduct_posSemidef w (fun i => (hw i).le) 1 zero_le_one le_rfl) hS (c := 1)
    simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    exact C003B.TracialAllState.kernelSupported_of_posDef
      (labelProduct_posDef w hw _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)))

/-- A full PSD pair with exact common diagonal helper and actual finite entropy x.
This is a witness inside the unrestricted coherent PSD domain. -/
theorem diagonal_exact_nonempty (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (realDiagonal w) .exact x).Nonempty := by
  have hR := labelProduct_posSemidef w (fun i => (hw i).le) 1 zero_le_one le_rfl
  have hS := labelProduct_posSemidef w (fun i => (hw i).le) (Real.exp (-x))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  let P : PSDPair H := ⟨labelProduct w 1, labelProduct w (Real.exp (-x)), hR, hS⟩
  refine ⟨P, labelProduct_helperMarginal w 1,
    labelProduct_helperMarginal w (Real.exp (-x)), ?_⟩
  apply (extendedInputCost_eq_finite_iff P x).mpr
  exact ⟨labelProduct_supported w hw x hx hS, labelProduct_relativeEntropy w hw hsum x⟩

/-- Exact-x witnesses also belong to the source budget domain. -/
theorem diagonal_budget_nonempty (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (realDiagonal w) .budget x).Nonempty := by
  obtain ⟨P,hP⟩ := diagonal_exact_nonempty w hw hsum x hx
  exact ⟨P,hP.1,hP.2.1,hP.2.2.le⟩

/-- Source repeated helper, with its actual N,p,q and no extra normalization
or product-Umegaki identity assumed. -/
theorem repeatedHelper_exact_nonempty (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (repeatedHelper N p q) .exact x).Nonempty := by
  let w : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ => p/(N:ℝ)) (fun _ => q/(N:ℝ))
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hw (i) : 0 < w i := by
    cases i with
    | inl i => exact div_pos (hq.trans hqp) hNp
    | inr i => exact div_pos hq hNp
  have hsum : ∑ i, w i = 1 := by
    simp only [w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNp.ne']
    nlinarith
  have hhelper : realDiagonal w = repeatedHelper N p q := by
    apply congrArg Matrix.diagonal
    funext i
    cases i <;> rfl
  rw [← hhelper]
  exact diagonal_exact_nonempty w hw hsum x hx

theorem repeatedHelper_budget_nonempty (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (repeatedHelper N p q) .budget x).Nonempty := by
  obtain ⟨P,hP⟩ := repeatedHelper_exact_nonempty N hN p q hq hqp hpq1 x hx
  exact ⟨P,hP.1,hP.2.1,hP.2.2.le⟩

/-- Both source input conventions have nonempty physical domains at every
finite nonnegative x. No domain-nonemptiness premise remains. -/
theorem repeatedHelper_nonempty (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (repeatedHelper N p q) mode x).Nonempty := by
  cases mode with
  | exact => exact repeatedHelper_exact_nonempty N hN p q hq hqp hpq1 x hx
  | budget => exact repeatedHelper_budget_nonempty N hN p q hq hqp hpq1 x hx

omit [Fintype H] in
/-- The diagonal construction is precisely the binary label state tensor helper. -/
lemma labelProduct_eq_tensor (w : H → ℝ) (r : ℝ) :
    labelProduct w r = binaryState r ⊗ₖ realDiagonal w := by
  ext ⟨b,i⟩ ⟨c,j⟩
  by_cases hb : b = c
  · subst c
    by_cases hij : i = j
    · subst j
      by_cases hb0 : b = 0 <;>
        simp [labelProduct,binaryState,binarySpectrum,realDiagonal,Matrix.kroneckerMap_apply,hb0]
    · simp [labelProduct,binaryState,binarySpectrum,realDiagonal,Matrix.kroneckerMap_apply,hij]
  · simp [labelProduct,binaryState,binarySpectrum,realDiagonal,Matrix.kroneckerMap_apply,hb]

end C149.DRE44.ExactDomainProduct
