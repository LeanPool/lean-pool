/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Recovery
public import LeanPool.LeanQuantumAlg.Algorithms.Teleportation

/-!
# Native singlet branches and the independent teleportation circuit

The independent Lean-QuantumAlg provider by QudeLeap Team (Apache-2.0)
formalizes the standard Phi-plus preparation and branch correction.
The accepted native resource is a singlet, and the native branch labels
and phases differ. We identify the actual vectors, then use the imported
correction theorem on the actual native branch. This is finite
amplitude algebra, not evidence of native measurement or messaging.
-/

@[expose] public section

open LeanDirac (UniformCell2)
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

namespace C19Teleportation

noncomputable section

open QuantumAlg QuantumAlg.PureState QuantumAlg.Gate

/-- The actual native two-component vector in the independent qubit basis. -/
def externalVector (v : UniformCell2) : QuantumAlg.StateVector 1 :=
  QuantumAlg.teleportInput (v 0) (v 1)

/-- Convert native idle, Z, Y, X labels to external circuit branch bits. -/
def externalBits (a : Fin 4) : Bool × Bool :=
  ![(false,false), (true,false), (true,true), (false,true)] a

/-- Branch phase in the external I, Z, XZ, X convention. -/
def externalPhase (a : Fin 4) : ℂ := ![-1, I, 1, -I] a

/-- The phase and unnormalized amplitude of the actual native branch. -/
def externalFactor (z y : ℂ) (a : Fin 4) : ℂ :=
  externalPhase a * (conj z * y)

private theorem externalVector_smul (c : ℂ) (v : UniformCell2) :
    externalVector (c • v) = c • externalVector v := by
  simp [externalVector, teleportInput, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

/-- Every actual native branch equals the independently defined branch
gate applied to the same input, with explicit phase and normalization. -/
theorem native_branch_eq_external (z y : ℂ) (v : UniformCell2) (a : Fin 4) :
    externalVector (branch z y v a) =
      externalFactor z y a •
        (teleportBranchGate (externalBits a).1 (externalBits a).2).applyVec
          (externalVector v) := by
  rcases four_columns z y v with ⟨h0,h1,h2,h3⟩
  fin_cases a
  · change externalVector (branch z y v 0) =
      externalFactor z y 0 •
        (teleportBranchGate (externalBits 0).1 (externalBits 0).2).applyVec (externalVector v)
    rw [h0]
    simp [externalVector, externalBits, externalFactor, externalPhase,
      teleportBranchGate, teleportInput,
      Gate.applyVec_add, Gate.applyVec_smul,
      Gate.one_applyVec,
      Pi.smul_apply,
      smul_eq_mul, smul_add, smul_smul]
  · change externalVector (branch z y v 1) =
      externalFactor z y 1 •
        (teleportBranchGate (externalBits 1).1 (externalBits 1).2).applyVec (externalVector v)
    rw [h1]
    simp [externalVector, externalBits, externalFactor, externalPhase,
      teleportBranchGate, teleportInput,
      Gate.applyVec_add, Gate.applyVec_smul,
      Z_applyVec_ket0, Z_applyVec_ket1, Pi.smul_apply,
      smul_eq_mul, smul_add, smul_smul]
    module
  · change externalVector (branch z y v 2) =
      externalFactor z y 2 •
        (teleportBranchGate (externalBits 2).1 (externalBits 2).2).applyVec (externalVector v)
    rw [h2]
    simp [externalVector, externalBits, externalFactor, externalPhase,
      teleportBranchGate, teleportInput, Gate.mul_applyVec,
      Gate.applyVec_add, Gate.applyVec_smul, Gate.applyVec_neg,
      X_applyVec_ket0, X_applyVec_ket1,
      Z_applyVec_ket0, Z_applyVec_ket1, Pi.smul_apply,
      smul_eq_mul, smul_add, smul_smul]
    module
  · change externalVector (branch z y v 3) =
      externalFactor z y 3 •
        (teleportBranchGate (externalBits 3).1 (externalBits 3).2).applyVec (externalVector v)
    rw [h3]
    simp [externalVector, externalBits, externalFactor, externalPhase,
      teleportBranchGate, teleportInput,
      Gate.applyVec_add, Gate.applyVec_smul,
      X_applyVec_ket0, X_applyVec_ket1,
      Pi.smul_apply,
      smul_eq_mul, smul_add, smul_smul]
    module

/-- Balanced native resources give the same half-amplitude scale
as the independent unnormalized circuit branches. -/
theorem native_external_factor_norm {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (a : Fin 4) : Complex.normSq (externalFactor z y a) = 1 / 4 := by
  have hp : Complex.normSq (externalPhase a) = 1 := by
    fin_cases a <;> simp [externalPhase]
  rw [externalFactor, Complex.normSq_mul, hp, one_mul, Complex.normSq_mul,
    Complex.normSq_conj, balanced_norm hz, balanced_norm hy]
  norm_num

/-- Independent circuit correction on the actual native branch recovers
the input after removing the exact native scalar. -/
theorem native_external_correction {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v : UniformCell2) (a : Fin 4) :
    (externalFactor z y a)⁻¹ •
      (teleportCorrection (externalBits a).1 (externalBits a).2).applyVec
        (externalVector (branch z y v a)) = externalVector v := by
  have hf : externalFactor z y a ≠ 0 := Complex.normSq_pos.mp (by
    rw [native_external_factor_norm hz hy]
    norm_num)
  have he :
      (teleportCorrection (externalBits a).1 (externalBits a).2).applyVec
        ((teleportBranchGate (externalBits a).1 (externalBits a).2).applyVec
          (externalVector v)) = externalVector v := by
    exact teleportation_correction_correct (externalBits a).1 (externalBits a).2 (v 0) (v 1)
  rw [native_branch_eq_external, Gate.applyVec_smul, he, smul_smul,
    inv_mul_cancel₀ hf, one_smul]

/-- The independent correction and actual native matched decoder agree
on the same native branch (not merely on separately chosen vectors). -/
theorem native_external_matched_decode {z : ℂ} (hz : balanced z) (v : UniformCell2)
    (a : Fin 4) :
    (externalFactor z z a)⁻¹ •
      (teleportCorrection (externalBits a).1 (externalBits a).2).applyVec
        (externalVector (branch z z v a)) =
      externalVector (decode a (branch z z v a)) := by
  rw [native_external_correction hz hz, recover hz]

/-- Embed the actual native two-qubit coefficient array in the independent
tensor basis, with the same big-endian order. -/
def externalPair (T : Coeff) : QuantumAlg.StateVector 2 :=
  T 0 0 • StateVector.tensor (ket0 : StateVector 1) (ket0 : StateVector 1) +
    T 0 1 • StateVector.tensor (ket0 : StateVector 1) (ket1 : StateVector 1) +
    T 1 0 • StateVector.tensor (ket1 : StateVector 1) (ket0 : StateVector 1) +
    T 1 1 • StateVector.tensor (ket1 : StateVector 1) (ket1 : StateVector 1)

/-- The native singlet is exactly the independent Phi-plus resource
rotated by XZ on its second qubit, up to the explicit native scale. -/
theorem native_pair_eq_external_bell (z : ℂ) :
    externalPair (pair z) = (z / QuantumAlg.PureState.invSqrt2) •
      (Gate.tensor (1 : Gate 1) (X * Z)).applyVec (QuantumAlg.bell : StateVector 2) := by
  have hb : (QuantumAlg.bell : StateVector 2) = invSqrt2 •
      (StateVector.tensor (ket0 : StateVector 1) (ket0 : StateVector 1) +
        StateVector.tensor (ket1 : StateVector 1) (ket1 : StateVector 1)) := bell_eq_tensor
  rw [hb]
  simp only [Gate.applyVec_smul, Gate.applyVec_add, Gate.tensor_applyVec_tensor,
    Gate.one_applyVec, Gate.mul_applyVec, Z_applyVec_ket0, Z_applyVec_ket1,
    X_applyVec_ket0, X_applyVec_ket1, Gate.applyVec_neg, StateVector.tensor_neg,
    smul_smul, smul_add]
  have hs : z / invSqrt2 * invSqrt2 = z := div_mul_cancel₀ z invSqrt2_ne_zero
  rw [hs]
  simp [externalPair, pair, smul_neg, neg_smul]

end

end C19Teleportation
