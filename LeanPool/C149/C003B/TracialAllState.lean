/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.BinaryPinchDPI
public import LeanPool.C149.C003B.SupportedRegularization

/-!
# Tracial input pairs with label coherence

Label pinching reduces faithful tracial input pairs to the extracted helper
effects and transfers the scalar relative-entropy coefficient bound.
-/

@[expose] public section


noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
namespace C003B.TracialAllState
open QuantumEntropy PositiveTrace TracialBinaryCQ BinaryPinchDPI SupportedRegularization
open C149.SchurGraph C149.SingularLogLeakage C149.GraphEntropyExpansion
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The diagonal block for the specified binary label. -/
def labelBlock (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (b : Fin 2) : Matrix n n ℂ :=
  R.submatrix (fun i => (b,i)) (fun i => (b,i))
/-- The first label block scaled by the helper dimension. -/
def extractedEffect (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix n n ℂ :=
  (Fintype.card n : ℝ) • labelBlock R 0

/-- The helper marginal is the normalized identity. -/
def TracialMarginal (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Prop :=
  helperMarginal R = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)

omit [Fintype n] [DecidableEq n] in
lemma labelBlock_posDef {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosDef) (b : Fin 2) : (labelBlock R b).PosDef :=
  hR.submatrix (by intro i j h; exact Prod.mk.inj h |>.2)

omit [Fintype n] [DecidableEq n] in
lemma labelBlock_posSemidef {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosSemidef) (b : Fin 2) : (labelBlock R b).PosSemidef :=
  hR.submatrix _

lemma extractedEffect_complement [Nonempty n]
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : TracialMarginal R) :
    1-extractedEffect R = (Fintype.card n : ℝ) • labelBlock R 1 := by
  have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : labelBlock R 0 + labelBlock R 1 =
      (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
    rw [← hR]
    ext i j
    simp [helperMarginal,Fin.sum_univ_two,labelBlock]
  have h := congrArg (fun M => (Fintype.card n : ℝ) • M) he
  rw [smul_add,smul_smul,mul_inv_cancel₀ hc,one_smul] at h
  unfold extractedEffect
  rw [← h]
  abel

lemma extractedEffect_faithful [Nonempty n]
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosDef)
    (htr : TracialMarginal R) : FaithfulEffect (extractedEffect R) := by
  have hc : (0:ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨(labelBlock_posDef hR 0).smul hc,
    by rw [extractedEffect_complement htr]; exact (labelBlock_posDef hR 1).smul hc⟩

/-- Literal reconstruction, including zero off-diagonal label blocks. -/
theorem binaryPinch_eq_pinchedState [Nonempty n]
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : TracialMarginal R) :
    binaryPinch R = pinchedState (extractedEffect R) := by
  apply Matrix.ext
  rintro ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b
  · change binaryPinch R (0,i) (0,j) = pinchedState (extractedEffect R) (0,i) (0,j)
    rw [(pinchedState_blocks (extractedEffect R) i j).1]
    simp [binaryPinch, extractedEffect, labelBlock, Complex.real_smul]
  · change binaryPinch R (0,i) (1,j) = pinchedState (extractedEffect R) (0,i) (1,j)
    rw [(pinchedState_blocks (extractedEffect R) i j).2.2.1]
    simp [binaryPinch]
  · change binaryPinch R (1,i) (0,j) = pinchedState (extractedEffect R) (1,i) (0,j)
    rw [(pinchedState_blocks (extractedEffect R) i j).2.2.2]
    simp [binaryPinch]
  · change binaryPinch R (1,i) (1,j) = pinchedState (extractedEffect R) (1,i) (1,j)
    rw [(pinchedState_blocks (extractedEffect R) i j).2.1,extractedEffect_complement hR]
    simp [binaryPinch, labelBlock, Complex.real_smul]

omit [Fintype m] [DecidableEq m] in
lemma binaryCQAction_eq_cqOutput [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : TracialMarginal R) :
    binaryCQAction τ₀ τ₁ R = cqOutput τ₀ τ₁ (extractedEffect R) := by
  rw [← binaryCQAction_binaryPinch, binaryPinch_eq_pinchedState hR,binaryCQAction_pinched]

/-- Every scalar coefficient upper bound transfers to arbitrary coherent faithful
tracial input pairs. Pinching DPI is a proved dependency, not a premise. -/
theorem scalar_bound_transfer_faithful [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q)
    {R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : IsFaithfulDensity R) (hS : IsFaithfulDensity S)
    (hRm : TracialMarginal R) (hSm : TracialMarginal S) :
    quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) ≤
      η * quantumRelEntropy R S := by
  rw [binaryCQAction_eq_cqOutput τ₀ τ₁ hRm,binaryCQAction_eq_cqOutput τ₀ τ₁ hSm]
  calc
    _ ≤ η * quantumRelEntropy (pinchedState (extractedEffect R))
        (pinchedState (extractedEffect S)) :=
      scalar_bound_transfer τ₀ τ₁ hτ η hη
        (extractedEffect_faithful hR.1 hRm) (extractedEffect_faithful hS.1 hSm)
    _ = η * quantumRelEntropy (binaryPinch R) (binaryPinch S) := by
      rw [binaryPinch_eq_pinchedState hRm,binaryPinch_eq_pinchedState hSm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (quantumRelEntropy_binaryPinch_le R S hR.1 hS.1) hη0

/-- Equality of all nonnegative admissible coefficient upper bounds at any fixed
finite helper dimension, including original inputs with measured-label coherence. -/
theorem scalar_bound_iff_faithful_tracial_bound [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) (hη0 : 0 ≤ η) :
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q) ↔
    (∀ R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      IsFaithfulDensity R → IsFaithfulDensity S → TracialMarginal R → TracialMarginal S →
      quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) ≤
        η * quantumRelEntropy R S) := by
  constructor
  · intro h R S hR hS hRm hSm
    exact scalar_bound_transfer_faithful τ₀ τ₁ hτ η hη0 h hR hS hRm hSm
  · intro h
    apply (scalar_bound_iff_faithful_pinched_bound (n:=n) τ₀ τ₁ hτ η).mpr
    intro A B hA hB
    have hPA := faithful_pinched_physical τ₀ τ₁ hτ hA
    have hPB := faithful_pinched_physical τ₀ τ₁ hτ hB
    simpa only [binaryCQAction_pinched] using
      h _ _ hPA.1 hPB.1 hPA.2.2 hPB.2.2

end C003B.TracialAllState
