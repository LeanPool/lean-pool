/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-! C113 Modular Lift for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual Mathlib continuous-functional-calculus positive square root. -/
noncomputable def intensityRoot (M Q : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt (M * Q * M)

/-- DRE13 equation (24), using the actual matrix nonsingular inverse. -/
noncomputable def positiveLift (M Q : Matrix n n ℂ) : Matrix n n ℂ :=
  intensityRoot M Q * M⁻¹

omit [DecidableEq n] in
lemma sandwich_posSemidef {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) : (M * Q * M).PosSemidef := by
  simpa only [hM.isHermitian.eq] using hQ.conjTranspose_mul_mul_same M

lemma intensityRoot_posSemidef {M Q : Matrix n n ℂ}
    (_hM : M.PosDef) (_hQ : Q.PosSemidef) : (intensityRoot M Q).PosSemidef := by
  exact (CFC.sqrt_nonneg _).posSemidef

lemma intensityRoot_sq {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    intensityRoot M Q * intensityRoot M Q = M * Q * M := by
  exact CFC.sqrt_mul_sqrt_self _ (sandwich_posSemidef hM hQ).nonneg

lemma positiveLift_mul {M Q : Matrix n n ℂ}
    (hM : M.PosDef) : positiveLift M Q * M = intensityRoot M Q := by
  let _ := hM.isUnit.invertible
  simp [positiveLift, Matrix.mul_assoc]

lemma positiveLift_modular {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    M * (positiveLift M Q)ᴴ = intensityRoot M Q := by
  let _ := hM.isUnit.invertible
  simp [positiveLift, Matrix.conjTranspose_mul,
    hM.isHermitian.inv.eq, (intensityRoot_posSemidef hM hQ).isHermitian.eq,
    ← Matrix.mul_assoc]

lemma positiveLift_intensity {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    (positiveLift M Q)ᴴ * positiveLift M Q = Q := by
  let _ := hM.isUnit.invertible
  simp only [positiveLift, Matrix.conjTranspose_mul,
    hM.isHermitian.inv.eq, (intensityRoot_posSemidef hM hQ).isHermitian.eq]
  calc
    M⁻¹ * intensityRoot M Q * (intensityRoot M Q * M⁻¹) =
        M⁻¹ * (intensityRoot M Q * intensityRoot M Q) * M⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = M⁻¹ * (M * Q * M) * M⁻¹ := by rw [intensityRoot_sq hM hQ]
    _ = Q := by simp [← Matrix.mul_assoc]

omit [DecidableEq n] in
lemma sandwich_posDef {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosDef) : (M * Q * M).PosDef := by
  simpa only [hM.isHermitian.eq] using hQ.conjTranspose_mul_mul_same hM.mulVec_injective

lemma intensityRoot_posDef {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosDef) : (intensityRoot M Q).PosDef := by
  apply (intensityRoot_posSemidef hM hQ.posSemidef).posDef_iff_isUnit.mpr
  exact (CFC.isUnit_sqrt_iff _ (sandwich_posDef hM hQ).posSemidef.nonneg).mpr
    (sandwich_posDef hM hQ).isUnit

/-- Positivity of the lift's real trace, proved through a positive congruence;
no positivity of the non-Hermitian lift itself is asserted. -/
lemma positiveLift_trace_pos [Nonempty n] {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosDef) : 0 < (Matrix.trace (positiveLift M Q)).re := by
  let S : Matrix n n ℂ := CFC.sqrt M⁻¹
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff _ hM.inv.posSemidef.nonneg).mpr hM.inv.isUnit
  have hSS : S * S = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hM.inv.posSemidef.nonneg
  have hA : (S * intensityRoot M Q * S).PosDef := by
    simpa only [hS.isHermitian.eq] using
      (intensityRoot_posDef hM hQ).conjTranspose_mul_mul_same hS.mulVec_injective
  have ht : Matrix.trace (S * intensityRoot M Q * S) = Matrix.trace (positiveLift M Q) := by
    rw [Matrix.trace_mul_cycle]
    simp only [hSS, positiveLift]
    exact Matrix.trace_mul_comm _ _
  rw [← ht]
  exact (Complex.pos_iff.mp hA.trace_pos).1

lemma positiveLift_trace_star {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    star (Matrix.trace (positiveLift M Q)) = Matrix.trace (positiveLift M Q) := by
  rw [← Matrix.trace_conjTranspose]
  simp only [positiveLift, Matrix.conjTranspose_mul, hM.isHermitian.inv.eq,
    (intensityRoot_posSemidef hM hQ).isHermitian.eq]
  exact Matrix.trace_mul_comm _ _

lemma positiveLift_trace_im {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    (Matrix.trace (positiveLift M Q)).im = 0 := by
  have h := congrArg Complex.im (positiveLift_trace_star hM hQ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Complex scalar whose imaginary part is zero: the ordinary trace average. -/
noncomputable def traceMean (M Q : Matrix n n ℂ) : ℂ :=
  Matrix.trace (positiveLift M Q) / (Fintype.card n : ℂ)

/-- Subtract the scalar thermal mean from the lifted operator. -/
noncomputable def centeredLift (M Q : Matrix n n ℂ) : Matrix n n ℂ :=
  positiveLift M Q - traceMean M Q • (1 : Matrix n n ℂ)

lemma traceMean_star {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    star (traceMean M Q) = traceMean M Q := by
  simp only [traceMean, star_div₀, positiveLift_trace_star hM hQ, star_natCast]

lemma traceMean_im {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) : (traceMean M Q).im = 0 := by
  have h := congrArg Complex.im (traceMean_star hM hQ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

lemma centeredLift_trace [Nonempty n] (M Q : Matrix n n ℂ) :
    Matrix.trace (centeredLift M Q) = 0 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card n ≠ 0)
  simp only [centeredLift, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, traceMean]
  field_simp
  ring

lemma centeredLift_modular {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    M * (centeredLift M Q)ᴴ = centeredLift M Q * M := by
  simp only [centeredLift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, traceMean_star hM hQ, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    positiveLift_modular hM hQ, positiveLift_mul hM]

lemma centeredLift_intensity {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    (centeredLift M Q)ᴴ * centeredLift M Q =
      Q - traceMean M Q • (positiveLift M Q + (positiveLift M Q)ᴴ) +
        (traceMean M Q)^2 • (1 : Matrix n n ℂ) := by
  simp only [centeredLift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, traceMean_star hM hQ, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul,
    positiveLift_intensity hM hQ, smul_add, smul_sub, pow_two]
  abel

/-- Join of the kernel-verified finite algebra needed in DRE13 §5. -/
theorem modular_intensity_lift [Nonempty n] {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosDef) :
    let P := intensityRoot M Q
    let L := positiveLift M Q
    let C := centeredLift M Q
    Lᴴ * L = Q ∧ M * Lᴴ = P ∧ L * M = P ∧
      (Matrix.trace L).im = 0 ∧ (traceMean M Q).im = 0 ∧
      Matrix.trace C = 0 ∧ M * Cᴴ = C * M ∧
      Cᴴ * C = Q - traceMean M Q • (L + Lᴴ) +
        (traceMean M Q)^2 • (1 : Matrix n n ℂ) := by
  exact ⟨positiveLift_intensity hM hQ.posSemidef,
    positiveLift_modular hM hQ.posSemidef, positiveLift_mul hM,
    positiveLift_trace_im hM hQ.posSemidef, traceMean_im hM hQ.posSemidef,
    centeredLift_trace M Q, centeredLift_modular hM hQ.posSemidef,
    centeredLift_intensity hM hQ.posSemidef⟩

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Each entry is bounded by the genuine L2 operator norm. -/
lemma entry_norm_le_operator (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e := PiLp.single (β := fun _ : n => ℂ) 2 j (1 : ℂ)
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have he : (T e) i = A i j := by
    simp only [e, T, PiLp.single, Matrix.toEuclideanCLM_toLp, PiLp.toLp_apply,
      Matrix.mulVec_single_one, Matrix.col_apply]
  calc
    ‖A i j‖ = ‖(T e) i‖ := by rw [he]
    _ ≤ ‖T e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
    _ = ‖A‖ := by simp [e, T, Matrix.l2_opNorm_toEuclideanCLM]

lemma trace_norm_le_operator (A : Matrix n n ℂ) :
    ‖Matrix.trace A‖ ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  calc
    ‖Matrix.trace A‖ ≤ ∑ i : n, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, ‖A‖ := Finset.sum_le_sum fun i _ ↦ entry_norm_le_operator A i i
    _ = (Fintype.card n : ℝ) * ‖A‖ := by simp

lemma traceMean_norm_le_operator [Nonempty n] (M Q : Matrix n n ℂ) :
    ‖traceMean M Q‖ ≤ ‖positiveLift M Q‖ := by
  have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [traceMean, norm_div, Complex.norm_natCast]
  exact (div_le_iff₀ hd).mpr <| by
    simpa only [mul_comm] using trace_norm_le_operator (positiveLift M Q)

/-- The algebraic gauge correction appearing on the right side of DRE13 equation (26).
This definition does not postulate or formalize the thermal completion operator T. -/
noncomputable def centeringCorrection (M Q : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I * traceMean M Q / 2) • ((positiveLift M Q)ᴴ - positiveLift M Q)

lemma centeringCorrection_norm_le [Nonempty n] {M Q : Matrix n n ℂ}
    (hM : M.PosDef) (hQ : Q.PosSemidef) :
    ‖centeringCorrection M Q‖ ≤ ‖Q‖ := by
  have hsub : ‖(positiveLift M Q)ᴴ - positiveLift M Q‖ ≤ 2 * ‖positiveLift M Q‖ := by
    calc
      _ ≤ ‖(positiveLift M Q)ᴴ‖ + ‖positiveLift M Q‖ := norm_sub_le _ _
      _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
  calc
    ‖centeringCorrection M Q‖ =
        (‖traceMean M Q‖ / 2) * ‖(positiveLift M Q)ᴴ - positiveLift M Q‖ := by
      simp [centeringCorrection, norm_smul]
    _ ≤ (‖traceMean M Q‖ / 2) * (2 * ‖positiveLift M Q‖) := by gcongr
    _ = ‖traceMean M Q‖ * ‖positiveLift M Q‖ := by ring
    _ ≤ ‖positiveLift M Q‖ * ‖positiveLift M Q‖ :=
      mul_le_mul_of_nonneg_right (traceMean_norm_le_operator M Q) (norm_nonneg _)
    _ = ‖Q‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, positiveLift_intensity hM hQ]

end OperatorNorm


end C113
