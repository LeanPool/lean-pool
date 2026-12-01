/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ExactDomainProduct
public import LeanPool.C149.C149DRE44OnePlane

/-! Actual faithful binary product witnesses with any exact finite nonnegative
input cost. The comparison as well as reference is strictly positive. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
namespace C149.DRE44.FaithfulExactNonempty
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.DRE44.PhysicalProfileSupremum C149.TwoEigenvalueGeometricWrapper
open C149.DRE44.ExactDomainProduct
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Smaller Bernoulli parameter whose divergence from one half is exactly x. -/
def exactParameter (x : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - Real.exp (-2*x))) / 2

lemma exactParameter_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 < exactParameter x ∧ exactParameter x ≤ 1/2 ∧ exactParameter x < 1 := by
  have hepos := Real.exp_pos (-2*x)
  have hele : Real.exp (-2*x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsnon := Real.sqrt_nonneg (1 - Real.exp (-2*x))
  have hssq := Real.sq_sqrt (show 0 ≤ 1 - Real.exp (-2*x) by linarith)
  have hslt : Real.sqrt (1 - Real.exp (-2*x)) < 1 := by nlinarith
  unfold exactParameter
  constructor
  · linarith
  constructor <;> linarith

lemma exactParameter_product (x : ℝ) (hx : 0 ≤ x) :
    4 * exactParameter x * (1-exactParameter x) = Real.exp (-2*x) := by
  have hele : Real.exp (-2*x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hssq := Real.sq_sqrt (show 0 ≤ 1 - Real.exp (-2*x) by linarith)
  unfold exactParameter
  nlinarith

lemma half_binary_entropy_exact (x : ℝ) (hx : 0 ≤ x) :
    (1/2:ℝ) * (Real.log (1/2:ℝ) - Real.log (exactParameter x)) +
      (1/2:ℝ) * (Real.log (1/2:ℝ) - Real.log (1-exactParameter x)) = x := by
  obtain ⟨hs,_,hs1⟩ := exactParameter_bounds x hx
  have hsn : 0 < 1-exactParameter x := by linarith
  have hloghalf : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogfour : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  have hlog := congrArg Real.log (exactParameter_product x hx)
  rw [Real.log_mul (mul_pos (by norm_num) hs).ne' hsn.ne',
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hs.ne', Real.log_exp,
    hlogfour] at hlog
  rw [hloghalf]
  linarith

/-- Actual diagonal Umegaki entropy of faithful Bernoulli products. -/
lemma labelProduct_half_relativeEntropy (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    quantumRelEntropy (labelProduct w (1/2)) (labelProduct w s) =
      (1/2:ℝ) * (Real.log (1/2:ℝ) - Real.log s) +
        (1/2:ℝ) * (Real.log (1/2:ℝ) - Real.log (1-s)) := by
  rw [labelProduct, labelProduct, quantumRelEntropy_diagonal_totalized,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
  have hhalf : (1-(1/2:ℝ)) = 1/2 := by norm_num
  rw [hhalf]
  have hterm (i : H) (t : ℝ) (ht : 0 < t) :
      (1/2*w i) * (Real.log (1/2*w i) - Real.log (t*w i)) =
        ((1/2) * (Real.log (1/2:ℝ) - Real.log t)) * w i := by
    rw [Real.log_mul (by norm_num : (1/2:ℝ) ≠ 0) (hw i).ne',
      Real.log_mul ht.ne' (hw i).ne']
    ring
  simp_rw [hterm _ s hs, hterm _ (1-s) (by linarith)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

@[simp] lemma exactParameter_zero : exactParameter 0 = 1/2 := by
  norm_num [exactParameter]

/-- Both actual physical input matrices are faithful, have the exact common
helper, and have ordinary finite Umegaki cost exactly x, also at x=0. -/
theorem diagonal_faithful_exact_witness (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P : PSDPair H, P.comparison.PosDef ∧ P.reference.PosDef ∧
      helperMarginal P.comparison = realDiagonal w ∧
      helperMarginal P.reference = realDiagonal w ∧
      extendedInputCost P = (x:EReal) := by
  have hR := labelProduct_posDef w hw (1/2) (by norm_num) (by norm_num)
  obtain ⟨hs,_,hs1⟩ := exactParameter_bounds x hx
  have hS := labelProduct_posDef w hw (exactParameter x) hs hs1
  let P : PSDPair H := ⟨labelProduct w (1/2), labelProduct w (exactParameter x),
    hR.posSemidef, hS.posSemidef⟩
  refine ⟨P,hR,hS,labelProduct_helperMarginal w (1/2),
    labelProduct_helperMarginal w (exactParameter x),?_⟩
  apply (extendedInputCost_eq_finite_iff P x).mpr
  refine ⟨C003B.TracialAllState.kernelSupported_of_posDef hS,?_⟩
  exact (labelProduct_half_relativeEntropy w hw hsum (exactParameter x) hs hs1).trans
    (half_binary_entropy_exact x hx)

/-- Exact-input faithful witnesses also supply either ordinary source mode. -/
theorem diagonal_faithful_nonempty (w : H → ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P ∈ admissiblePairs (realDiagonal w) mode x,
      P.comparison.PosDef ∧ P.reference.PosDef := by
  obtain ⟨P,hR,hS,hmR,hmS,he⟩ := diagonal_faithful_exact_witness w hw hsum x hx
  refine ⟨P,⟨hmR,hmS,?_⟩,hR,hS⟩
  cases mode with
  | exact => exact he
  | budget => exact he.le

/-- The actual repeated helper with its source parameters has faithful exact
witnesses; no helper normalization or tensor entropy identity is assumed. -/
theorem repeatedHelper_faithful_exact_witness (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P : PSDPair (Fin N ⊕ Fin N), P.comparison.PosDef ∧ P.reference.PosDef ∧
      helperMarginal P.comparison = repeatedHelper N p q ∧
      helperMarginal P.reference = repeatedHelper N p q ∧
      extendedInputCost P = (x:EReal) := by
  let w : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ => p/(N:ℝ)) (fun _ => q/(N:ℝ))
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hw (i) : 0 < w i := by
    cases i with
    | inl i => exact div_pos (hq.trans hqp) hNp
    | inr i => exact div_pos hq hNp
  have hsum : ∑ i, w i = 1 := by
    simp only [w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hNp.ne']
    nlinarith
  have hhelper : realDiagonal w = repeatedHelper N p q := by
    apply congrArg Matrix.diagonal
    funext i
    cases i <;> rfl
  rw [← hhelper]
  exact diagonal_faithful_exact_witness w hw hsum x hx

/-- Every finite nonnegative exact or budget domain of an actual positive
repeated helper contains a pair with faithful comparison and reference. -/
theorem repeatedHelper_faithful_nonempty (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P ∈ admissiblePairs (repeatedHelper N p q) mode x,
      P.comparison.PosDef ∧ P.reference.PosDef := by
  obtain ⟨P,hR,hS,hmR,hmS,he⟩ :=
    repeatedHelper_faithful_exact_witness N hN p q hq hqp hpq1 x hx
  refine ⟨P,⟨hmR,hmS,?_⟩,hR,hS⟩
  cases mode with
  | exact => exact he
  | budget => exact he.le

/-- Literal Fin 2 helper coordinates of the qubit manuscript formulation. -/
theorem qubit_faithful_exact_witness (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P : PSDPair (Fin 2), P.comparison.PosDef ∧ P.reference.PosDef ∧
      helperMarginal P.comparison = C149.DRE44OnePlane.tau p q ∧
      helperMarginal P.reference = C149.DRE44OnePlane.tau p q ∧
      extendedInputCost P = (x:EReal) := by
  let w : Fin 2 → ℝ := fun i => if i = 0 then p else q
  have hw (i) : 0 < w i := by
    dsimp [w]
    split_ifs
    · exact hq.trans hqp
    · exact hq
  have hsum : ∑ i, w i = 1 := by
    simpa [w,Fin.sum_univ_two] using hpq1
  have hhelper : realDiagonal w = C149.DRE44OnePlane.tau p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realDiagonal,w,C149.DRE44OnePlane.tau,C149.DRE44OnePlane.liftR,
        C149.DRE43LocalCandidate.dMat]
  rw [← hhelper]
  exact diagonal_faithful_exact_witness w hw hsum x hx

theorem qubit_faithful_nonempty (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    ∃ P ∈ admissiblePairs (C149.DRE44OnePlane.tau p q) mode x,
      P.comparison.PosDef ∧ P.reference.PosDef := by
  obtain ⟨P,hR,hS,hmR,hmS,he⟩ := qubit_faithful_exact_witness p q hq hqp hpq1 x hx
  refine ⟨P,⟨hmR,hmS,?_⟩,hR,hS⟩
  cases mode with
  | exact => exact he
  | budget => exact he.le

end C149.DRE44.FaithfulExactNonempty
