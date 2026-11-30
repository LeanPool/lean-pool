/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ComparisonEffects

/-! An explicit zero-cost comparison for the actual weighted-compatible
positive generators. The positive spectral projector is constructed and proved
variational in the accepted PositiveTrace module. -/

@[expose] public section


noncomputable section
open Matrix Unitary
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
open C003B.PositiveTrace
  (spectralEffect spectralEffect_isEffect spectralEffect_mul trace_mul_nonneg)
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Multiplication by the genuine positive spectral projector preserves a PSD matrix. -/
theorem positiveProjector_fixes (B : Matrix H H ℂ) (hB : B.PosSemidef) :
    spectralEffect hB.isHermitian * B = B := by
  rw [spectralEffect_mul, (CFC.posPart_eq_self B).mpr hB.nonneg]

/-- A right-annihilated Hermitian matrix has its positive spectral subspace
annihilated too. This is proved entrywise in its actual eigenbasis. -/
theorem positiveProjector_annihilated (A B : Matrix H H ℂ) (hB : B.IsHermitian)
    (hAB : A * B = 0) : A * spectralEffect hB = 0 := by
  let U := hB.eigenvectorUnitary
  let D : Matrix H H ℂ := Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))
  let P : Matrix H H ℂ := Matrix.diagonal (fun i => if 0<hB.eigenvalues i then 1 else 0)
  have hBU : B*(U:Matrix H H ℂ)=(U:Matrix H H ℂ)*D := by
    conv_lhs => arg 1; rw [hB.spectral_theorem]
    simp only [conjStarAlgAut_apply, Matrix.mul_assoc, U, D, Unitary.coe_star_mul_self,
      Matrix.mul_one, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  have hAUD : (A*(U:Matrix H H ℂ))*D=0 := by
    rw [Matrix.mul_assoc,←hBU,←Matrix.mul_assoc,hAB,Matrix.zero_mul]
  have hAUP : (A*(U:Matrix H H ℂ))*P=0 := by
    ext i j
    have hj := congrArg (fun Q : Matrix H H ℂ => Q i j) hAUD
    simp only [D,Matrix.mul_diagonal,Matrix.zero_apply] at hj
    simp only [P,Matrix.mul_diagonal,Matrix.zero_apply]
    split_ifs with hp
    · have hn : (hB.eigenvalues j : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
      have hz := (mul_eq_zero.mp hj).resolve_right hn
      simp [hz]
    · simp
  change A*((U:Matrix H H ℂ)*P*(U:Matrix H H ℂ)ᴴ)=0
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hAUP,Matrix.zero_mul]

/-- Weighted source compatibility becomes ordinary orthogonality after the
literal helper square root, without a chosen diagonal helper basis. -/
theorem sandwich_compatible (tau G0 G1 : Matrix H H ℂ) (htau : 0 ≤ tau)
    (hcomp : G0 * tau * G1 = 0) : sandwich tau G0 * sandwich tau G1=0 := by
  unfold sandwich
  calc
    _ = CFC.sqrt tau * (G0*(CFC.sqrt tau*CFC.sqrt tau)*G1) * CFC.sqrt tau := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [sqrt_square tau htau,hcomp,Matrix.mul_zero,Matrix.zero_mul]

theorem X_trace_sandwich (tau G0 G1 E : Matrix H H ℂ) (htau : 0 ≤ tau) :
    X tau G0 G1 E = rTr (E*sandwich tau G0) + rTr ((1-E)*sandwich tau G1) := by
  unfold X
  rw [←sandwich_complement tau E htau,trace_sandwich,trace_sandwich]

/-- The fixed-generator effect problem contains an actual zero-cost effect.
The projector equals one on sqrt(tau) ran G1 and zero on sqrt(tau) ran G0. -/
theorem exists_zeroCost_effect (tau G0 G1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) :
    ∃ E : Matrix H H ℂ, Effect E ∧ X tau G0 G1 E=0 := by
  let A := sandwich tau G0
  let B := sandwich tau G1
  have hA : A.PosSemidef := (sandwich_nonneg tau G0 hG0).posSemidef
  have hB : B.PosSemidef := (sandwich_nonneg tau G1 hG1).posSemidef
  let E := spectralEffect hB.isHermitian
  have hAB : A*B=0 := sandwich_compatible tau G0 G1 htau hcomp
  have hAE : A*E=0 := positiveProjector_annihilated A B hB.isHermitian hAB
  have hEB : E*B=B := positiveProjector_fixes B hB
  refine ⟨E,spectralEffect_isEffect hB.isHermitian,?_⟩
  rw [X_trace_sandwich tau G0 G1 E htau]
  change rTr (E*A)+rTr ((1-E)*B)=0
  rw [rTr_mul_comm E A,hAE,Matrix.sub_mul,Matrix.one_mul,hEB,sub_self]
  simp [C003B.BlockGap.rTr]

/-- Positivity and the operator upper bounds imply the actual objective is
between zero and the actual input cost for every effect. -/
theorem objective_bounds (tau G0 G1 B0 B1 E : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hE : Effect E) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    0≤Y tau B0 B1 E ∧ Y tau B0 B1 E≤X tau G0 G1 E := by
  have hc := sandwich_comparison tau E htau hE
  have hc1 : (tau-sandwich tau E).PosSemidef := (sub_nonneg.mpr hc.2).posSemidef
  have hy0 := trace_mul_nonneg hc.1.posSemidef hB0.posSemidef
  have hy1 := trace_mul_nonneg hc1 hB1.posSemidef
  have hd0 := trace_mul_nonneg hc.1.posSemidef (Matrix.le_iff.mp hBG0)
  have hd1 := trace_mul_nonneg hc1 (Matrix.le_iff.mp hBG1)
  simp only [Matrix.mul_sub,C003B.PositiveTrace.rTr_sub] at hd0 hd1
  change 0≤C003B.PositiveTrace.rTr _+C003B.PositiveTrace.rTr _ ∧ _
  constructor
  · linarith
  · change C003B.PositiveTrace.rTr _+C003B.PositiveTrace.rTr _ ≤
      C003B.PositiveTrace.rTr _+C003B.PositiveTrace.rTr _
    linarith

theorem exists_zeroCost_zeroValue_effect (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    ∃ E : Matrix H H ℂ, Effect E ∧ X tau G0 G1 E=0 ∧ Y tau B0 B1 E=0 := by
  obtain ⟨E,hE,hX⟩ := exists_zeroCost_effect tau G0 G1 htau hG0 hG1 hcomp
  have hb := objective_bounds tau G0 G1 B0 B1 E htau hE hB0 hB1 hBG0 hBG1
  exact ⟨E,hE,hX,le_antisymm (by simpa [hX] using hb.2) hb.1⟩

end C149.ComparisonEffects
