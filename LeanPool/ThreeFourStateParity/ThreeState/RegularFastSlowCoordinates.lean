/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularSchurAlgebra

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateMinorCoefficient

/-! # Original C153 C.5: the literal fast-slow coordinate equations -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix.Norms.Operator

namespace C153.RegularFastSlow
open C153.RegularTwoState C153.ThreeStateC1 C153.FiniteSampleCH

/-- The split phase index, with one fast coordinate and two slow coordinates. -/
abbrev Phase := Unit ⊕ Fin 2
/-- The complete three-phase matrix in split block coordinates. -/
abbrev FullMat := Matrix Phase Phase ℂ
/-- A complete three-phase vector in split block coordinates. -/
abbrev FullVec := Phase → ℂ

/-- Divide each entry of a two-component coupling by the fast denominator. -/
def normalized (D : ℂ) (u : Vec) : Vec := fun i => u i / D

/-- The scalar pivot of the rank-one correction of the slow metric. -/
def pivot (U V : Vec) : ℂ := 1 + V ⬝ᵥ U

/-- The slow metric obtained by adding the rank-one correction to the identity. -/
def metric (U V : Vec) : Mat := 1 + vecMulVec U V

/-- The normalized fast-to-slow column in the triangular coordinate transform. -/
def shear (U V : Vec) : Vec := normalized (pivot U V) U

/-- The reduced generator after solving the slow metric equation. -/
def reduced (C : Mat) (U V : Vec) : Mat := (metric U V)⁻¹ * C

/-- The corrected fast decay coefficient in the transformed equations. -/
def fastCoeff (D : ℂ) (C : Mat) (U V : Vec) : ℂ :=
  D * pivot U V - V ⬝ᵥ (C *ᵥ shear U V)

/-- The reconstructed generator with physical couplings and the Schur center. -/
def regularGenerator (D : ℂ) (C : Mat) (U V : Vec) : FullMat :=
  blockGenerator D (C - D • vecMulVec U V) (D • U) (D • V)

theorem normalized_rescale (D : ℂ) (u : Vec) (hD : D ≠ 0) :
    D • normalized D u = u := by
  ext i
  simp only [normalized, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The transformed calculation starts at the literal one-plus-two matrix.
It does not replace the physical rate entries by an abstract model. -/
theorem normalize_literal_block (D : ℂ) (E : Mat) (u v : Vec) (hD : D ≠ 0) :
    regularGenerator D (correctedCenter D E u v) (normalized D u) (normalized D v) =
      blockGenerator D E u v := by
  unfold regularGenerator
  rw [normalized_rescale D u hD, normalized_rescale D v hD]
  have h : correctedCenter D E u v - D • vecMulVec (normalized D u) (normalized D v) = E := by
    ext i j
    simp only [correctedCenter, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, normalized]
    field_simp
    ring
  rw [h]

theorem correctedMetric_normalized (D : ℂ) (u v : Vec) (hD : D ≠ 0) :
    correctedMetric D u v = metric (normalized D u) (normalized D v) := by
  ext i j
  simp only [correctedMetric, metric, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, normalized]
  field_simp

theorem metric_det (U V : Vec) : (metric U V).det = pivot U V := by
  simp [metric, pivot, Matrix.det_fin_two, Matrix.add_apply,
    vecMulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem metric_inv (U V : Vec) (hα : pivot U V ≠ 0) :
    (metric U V)⁻¹ = 1 - vecMulVec (shear U V) V := by
  unfold shear normalized
  generalize ha : pivot U V = a at hα ⊢
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply, vecMulVec,
      Fin.sum_univ_two] <;>
    field_simp [hα] <;> rw [← ha] <;> simp [pivot, dotProduct, Fin.sum_univ_two] <;>
    ring_nf
  all_goals simp

/-- The fast coordinate after removing its linear dependence on the slow vector. -/
def fast (V : Vec) (x : ℂ) (y : Vec) : ℂ := x - V ⬝ᵥ y

/-- The slow coordinates after the second shear correction. -/
def slow (U V : Vec) (x : ℂ) (y : Vec) : Vec := y + fast V x y • shear U V

/-- The all-ones physical readout rewritten in the new slow coordinates. -/
def observation (V : Vec) : Vec := fun j => 1 + V j

/-- Rewrite the full state vector in the corrected fast and slow coordinates. -/
def transform (U V : Vec) (q : FullVec) : FullVec :=
  blockVector (fast V (q (.inl ())) (fun j => q (.inr j)))
    (slow U V (q (.inl ())) (fun j => q (.inr j)))

/-- The transformed initial slow state is the printed
T⁻¹(πS+Uπ₁), without normalizing either side by fiat. -/
theorem initial_slow_readback (U V : Vec) (x : ℂ) (y : Vec) (hα : pivot U V ≠ 0) :
    slow U V x y = (metric U V)⁻¹ *ᵥ (y + x • U) := by
  rw [metric_inv U V hα]
  ext i
  fin_cases i <;>
    simp [slow, fast, shear, normalized, Matrix.mulVec, Matrix.one_apply, Matrix.sub_apply,
      dotProduct, vecMulVec, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    simp only [pivot, dotProduct, Fin.sum_univ_two] at hα ⊢ <;>
    field_simp <;> ring

/-- Exact observed scalar after the coordinate change; the residual fast
term is retained rather than silently discarded. -/
theorem observation_readback (U V : Vec) (x : ℂ) (y : Vec) :
    x + ∑ j : Fin 2, y j =
      observation V ⬝ᵥ slow U V x y +
        (1 - observation V ⬝ᵥ shear U V) * fast V x y := by
  simp [observation, slow, fast, dotProduct, Fin.sum_univ_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The exact action of the literal normalized block on the actual vector. -/
theorem regularGenerator_mulVec (D : ℂ) (C : Mat) (U V : Vec) (x : ℂ) (y : Vec) :
    regularGenerator D C U V *ᵥ blockVector x y =
      blockVector (-D * fast V x y) (C *ᵥ y + (D * fast V x y) • U) := by
  ext i
  cases i <;>
    simp [regularGenerator, blockGenerator, blockVector, Matrix.fromBlocks, Matrix.mulVec,
      Matrix.sub_apply, dotProduct, Fin.sum_univ_two, fast, vecMulVec, smul_eq_mul] <;>
    ring

/-- The exact fast/slow equation after the change of coordinates.
This is the original matrix action, including both coupling terms. -/
theorem transformed_regular_action (D : ℂ) (C : Mat) (U V : Vec) (x : ℂ) (y : Vec)
    (hα : pivot U V ≠ 0) :
    transform U V (regularGenerator D C U V *ᵥ blockVector x y) =
      blockVector
        (-(fastCoeff D C U V) * fast V x y - V ⬝ᵥ (C *ᵥ slow U V x y))
        ((reduced C U V) *ᵥ slow U V x y - fast V x y • ((reduced C U V) *ᵥ shear U V)) := by
  rw [regularGenerator_mulVec]
  have hG : reduced C U V = (1 - vecMulVec (shear U V) V) * C := by
    rw [reduced, metric_inv U V hα]
  ext i
  cases i with
  | inl i =>
    simp [transform, blockVector, fastCoeff, slow, fast, shear, normalized, pivot,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [pivot, dotProduct, Fin.sum_univ_two] at hα
    field_simp
    ring
  | inr i =>
    rw [hG]
    fin_cases i <;>
      simp [transform, blockVector, slow, fast, shear, normalized, pivot, Matrix.mul_apply,
        Matrix.mulVec, Matrix.one_apply, Matrix.sub_apply, vecMulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp only [pivot, dotProduct, Fin.sum_univ_two] at hα <;>
      field_simp <;> ring

theorem trace_regularGenerator (D : ℂ) (C : Mat) (U V : Vec) :
    (regularGenerator D C U V).trace = C.trace - D * pivot U V := by
  simp [regularGenerator, blockGenerator, Matrix.fromBlocks, Matrix.trace, Fin.sum_univ_two,
    Matrix.sub_apply, pivot, dotProduct, vecMulVec, smul_eq_mul]
  ring

/-- The physical negative trace condition forces the fast damping, up to
the explicit bounded slow correction. Decay is not hypothesized. -/
theorem fast_real_part_from_trace (D : ℂ) (C : Mat) (U V : Vec) (d M : ℝ)
    (htrace : (regularGenerator D C U V).trace.re ≤ -d)
    (hslow : ‖C.trace - V ⬝ᵥ (C *ᵥ shear U V)‖ ≤ M) :
    d - M ≤ (fastCoeff D C U V).re := by
  rw [trace_regularGenerator, Complex.sub_re] at htrace
  have hc := Complex.abs_re_le_norm (C.trace - V ⬝ᵥ (C *ᵥ shear U V))
  have hlo : -M ≤ (C.trace - V ⬝ᵥ (C *ᵥ shear U V)).re :=
    (neg_le_neg (hc.trans hslow)).trans (neg_abs_le _)
  rw [Complex.sub_re] at hlo
  rw [fastCoeff, Complex.sub_re]
  linarith

end C153.RegularFastSlow
