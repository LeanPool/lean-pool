/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43FiniteRateLayer

/-! # Geometry of finite spectral rate cutoffs

Derive threshold-frame orthogonality and projector containment from the rate matrices.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43ThresholdSupport
open C003B.BlockGap C149.DRE43Completion C149.DRE43GramCompression
open C149.TwoEigenvalueGeometricWrapper
variable {k I J I₀ : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I₀] [DecidableEq I₀]

/-- Reconstruct the finite rate matrix from its unitary eigenbasis and rates. -/
def rateMatrix (E : Matrix.unitaryGroup k ℂ) (gamma : k → ℝ) : Matrix k k ℂ :=
  (E : Matrix k k ℂ)*diagonal (fun i => (gamma i:ℂ))*(E : Matrix k k ℂ)ᴴ

/-- Weighted orthogonality of actual positive-rate spectral frames follows
from G0 tau G1=0. No common eigenbasis is imposed. -/
theorem rate_cross_zero (E₀ E₁ : Matrix.unitaryGroup k ℂ) (gamma₀ gamma₁ : k → ℝ)
    (tau : Matrix k k ℂ)
    (hcompat : rateMatrix E₀ gamma₀ * tau * rateMatrix E₁ gamma₁ = 0)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (cutFrame E₀ (rateCut gamma₀ s))ᴴ*tau*cutFrame E₁ (rateCut gamma₁ t)=0 := by
  have hD : diagonal (fun i => (gamma₀ i:ℂ))*
      ((E₀ : Matrix k k ℂ)ᴴ*tau*(E₁ : Matrix k k ℂ))*
        diagonal (fun i => (gamma₁ i:ℂ))=0 := by
    have hh := congrArg (fun A : Matrix k k ℂ =>
      (E₀ : Matrix k k ℂ)ᴴ*A*(E₁ : Matrix k k ℂ)) hcompat
    have heq : (E₀ : Matrix k k ℂ)ᴴ*
        (rateMatrix E₀ gamma₀*tau*rateMatrix E₁ gamma₁)*(E₁ : Matrix k k ℂ) =
        ((E₀ : Matrix k k ℂ)ᴴ*(E₀ : Matrix k k ℂ))*
        diagonal (fun i => (gamma₀ i:ℂ))*
        ((E₀ : Matrix k k ℂ)ᴴ*tau*(E₁ : Matrix k k ℂ))*
        diagonal (fun i => (gamma₁ i:ℂ))*
        ((E₁ : Matrix k k ℂ)ᴴ*(E₁ : Matrix k k ℂ)) := by
      simp only [rateMatrix, Matrix.mul_assoc]
    have hE₀ : (E₀ : Matrix k k ℂ)ᴴ*(E₀ : Matrix k k ℂ)=1 := Unitary.coe_star_mul_self E₀
    have hE₁ : (E₁ : Matrix k k ℂ)ᴴ*(E₁ : Matrix k k ℂ)=1 := Unitary.coe_star_mul_self E₁
    rw [heq,hE₀,hE₁] at hh
    simpa using hh
  ext i j
  have hi : 0 < gamma₀ i.val := lt_of_le_of_lt hs (Finset.mem_filter.mp i.property).2
  have hj : 0 < gamma₁ j.val := lt_of_le_of_lt ht (Finset.mem_filter.mp j.property).2
  have hh := congrArg (fun A : Matrix k k ℂ => A i.val j.val) hD
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hh
  have hi' : (gamma₀ i.val:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  have hj' : (gamma₁ j.val:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hentry := (mul_eq_zero.mp hh).resolve_right hj'
  have hentry' := (mul_eq_zero.mp hentry).resolve_left hi'
  simpa [cutFrame, Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry'

omit [DecidableEq k] in
/-- Range inclusion in an isometric frame gives the actual orthogonal
projector equation, without cardinality assumptions. -/
theorem projection_eq_of_range (F : Matrix k I ℂ) (U : Matrix k I₀ ℂ)
    (hF : Fᴴ * F = 1)
    (hRange : LinearMap.range U.toEuclideanLin ≤ LinearMap.range F.toEuclideanLin) :
    F*Fᴴ*U=U := by
  let _ := Classical.decEq k
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := hRange (LinearMap.mem_range_self U.toEuclideanLin x)
  have hp : F*Fᴴ*F=F := by rw [Matrix.mul_assoc,hF,Matrix.mul_one]
  calc
    (F*Fᴴ*U).toEuclideanLin x = (F*Fᴴ).toEuclideanLin (U.toEuclideanLin x) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = (F*Fᴴ).toEuclideanLin (F.toEuclideanLin y) := by rw [hy]
    _ = (F*Fᴴ*F).toEuclideanLin y := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = U.toEuclideanLin x := by rw [hp,hy]

omit [DecidableEq k] [Fintype I₀] [DecidableEq I₀] in
/-- The source F=(tau W)^perp condition supplies the actual threshold
containment from weighted orthogonality. -/
theorem projection_eq_of_complement [Finite I₀] (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) (U : Matrix k I₀ ℂ)
    (hF : Fᴴ * F = 1) (hComp : FullWeightedComplement tau F W)
    (hcross : Uᴴ * tau * W = 0) : F*Fᴴ*U=U := by
  classical
  let _ := Fintype.ofFinite I₀
  apply projection_eq_of_range F U hF
  intro u hu
  obtain ⟨x,rfl⟩ := hu
  rw [hComp,LinearMap.orthogonal_range,LinearMap.mem_ker]
  have hzero : (tau*W)ᴴ*U=0 := by
    have hh := congrArg Matrix.conjTranspose hcross
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.mul_assoc] using hh
  have hx := congrArg (fun A : Matrix J I₀ ℂ => A.toEuclideanLin x) hzero
  simpa only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    map_zero, LinearMap.zero_apply] using hx

/-- Inclusions between actual eigenvector cut sets imply inclusion between
their orthogonal range projectors. -/
theorem cutFrame_projector_contains (E : Matrix.unitaryGroup k ℂ) (S T : Finset k)
    (hST : S ⊆ T) : cutFrame E T*(cutFrame E T)ᴴ*cutFrame E S=cutFrame E S := by
  have hinner (i : T) (j : S) :
      ((cutFrame E T)ᴴ*cutFrame E S) i j = if i.val=j.val then 1 else 0 := by
    have hh := congrArg (fun A : Matrix k k ℂ => A i.val j.val)
      (Unitary.coe_star_mul_self E)
    simpa [cutFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hh
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply,hinner]
  let jT : T := ⟨j.val,hST j.property⟩
  have heq (a : T) : (a.val=j.val) ↔ a=jT := by simp [jT,Subtype.ext_iff]
  simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

omit [DecidableEq k] in
/-- The capped second exponent is absent throughout the late interval. -/
lemma rateCut_eq_empty (gamma : k → ℝ) (alpha t : ℝ)
    (hcap : ∀ i, gamma i ≤ alpha) (ht : alpha ≤ t) : rateCut gamma t=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (not_lt_of_ge ((hcap i).trans ht)) (Finset.mem_filter.mp hi).2

omit [DecidableEq k] in
/-- With one empty label, the literal physical inverse-dual mass is exactly
a times the surviving input mass, including arbitrary comparison coherences. -/
theorem comparisonMass_empty_right [IsEmpty J]
    (C₀ C₁ : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) :
    comparisonMass C₀ C₁ c U Z=(1-c^2)*mass C₀ U := by
  have ha : 0 < 1-c^2 := by nlinarith
  have hcore : C149.DualGram.core c (Uᴴ*Z)=(1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => simp [C149.DualGram.core,Matrix.fromBlocks,Matrix.one_apply]
      | inr j => exact isEmptyElim j
    | inr i => exact isEmptyElim i
  have hinv : (gram c (Uᴴ*Z))⁻¹=(1-c^2) • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
    rw [C149.DRE43GramCompression.gram, hcore,
      C149.PhysicalHS.inv_real_smul isUnit_one (inv_ne_zero ha.ne')]
    simp
  rw [comparisonMass,hinv,Matrix.mul_smul,Matrix.mul_one,rTr_smul,comparisonWeight_trace]
  have hz : mass C₁ Z=0 := by simp [mass_eq_compressed_trace,rTr,Matrix.trace]
  rw [hz,add_zero]

end C149.DRE43ThresholdSupport
