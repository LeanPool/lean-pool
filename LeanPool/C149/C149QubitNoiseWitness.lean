/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41FixedOutputUmegaki

/-!
Pure qubit preparations at overlap one half and their quantitative noise witness.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.QubitNoiseWitness
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki

/-- Complex matrices indexed by the two qubit basis states. -/
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

/-- The source's actual pure qubit preparations at overlap one half. -/
def P (i : Fin 2) : Q := purePreparation (canonicalQubitFrame (1/2)) i

theorem P_eq (i : Fin 2) : P i =
    canonicalQubitFrame (1/2) * (Matrix.diagonal fun j => if j=i then 1 else 0) *
      (canonicalQubitFrame (1/2))ᴴ := rfl

theorem P_trace (i : Fin 2) : trace (P i) = 1 := by
  rw [P_eq]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  fin_cases i <;> norm_num [canonicalQubitFrame, Matrix.diagonal]
  have hs : (Real.sqrt (3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination hs / 4

/-- A positive finite constant; sharp norm estimates are unnecessary here. -/
def errorConstant : ℝ := ‖(1/2 : ℝ) • (1 : Q) - P 0‖ +
  ‖(1/2 : ℝ) • (1 : Q) - P 1‖ + 1

theorem errorConstant_pos : 0 < errorConstant := by
  unfold errorConstant
  positivity

theorem errorConstant_bound (i : Fin 2) :
    ‖(1/2 : ℝ) • (1 : Q) - P i‖ ≤ errorConstant := by
  have h0 := norm_nonneg ((1/2 : ℝ) • (1 : Q) - P 0)
  have h1 := norm_nonneg ((1/2 : ℝ) • (1 : Q) - P 1)
  fin_cases i
  · change ‖(1/2 : ℝ) • (1 : Q) - P 0‖ ≤ errorConstant
    unfold errorConstant
    linarith
  · change ‖(1/2 : ℝ) • (1 : Q) - P 1‖ ≤ errorConstant
    unfold errorConstant
    linarith

/-- Depolarization of the literal source preparation at rate gamma. -/
def sigma (i : Fin 2) (gamma T : ℝ) : Q :=
  (1-Real.exp (-T*gamma)) • P i + (Real.exp (-T*gamma)/2) • (1 : Q)

theorem sigma_trace (i : Fin 2) (gamma T : ℝ) : trace (sigma i gamma T) = 1 := by
  simp only [sigma, Matrix.trace_add, Matrix.trace_smul, P_trace, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat]
  simp only [Algebra.smul_def, mul_one]
  push_cast
  ring

theorem sigma_posSemidef (i : Fin 2) {gamma T : ℝ}
    (hgamma : 0 ≤ gamma) (hT : 0 ≤ T) : (sigma i gamma T).PosSemidef := by
  have he : Real.exp (-T*gamma) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ((purePreparation_posSemidef _ i).smul (sub_nonneg.mpr he)).add
    (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ Real.exp (-T*gamma)/2))

theorem sigma_floor (i : Fin 2) {gamma T : ℝ}
    (hgamma : 0 ≤ gamma) (hT : 0 ≤ T) :
    ((1/2)*Real.exp (-T*gamma)) • (1 : Q) ≤ sigma i gamma T := by
  have he : Real.exp (-T*gamma) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change (sigma i gamma T - ((1/2)*Real.exp (-T*gamma)) • (1 : Q)).PosSemidef
  have halg : sigma i gamma T - ((1/2)*Real.exp (-T*gamma)) • (1 : Q) =
      (1-Real.exp (-T*gamma)) • P i := by
    unfold sigma
    have heq : Real.exp (-T*gamma)/2 = (1/2)*Real.exp (-T*gamma) := by ring
    rw [heq, add_sub_cancel_right]
  rw [halg]
  exact (purePreparation_posSemidef _ i).smul (sub_nonneg.mpr he)

theorem sigma_error (i : Fin 2) (gamma T : ℝ) :
    ‖sigma i gamma T - P i‖ ≤ errorConstant*Real.exp (-T*gamma) := by
  have halg : sigma i gamma T - P i =
      Real.exp (-T*gamma) • ((1/2 : ℝ) • (1 : Q) - P i) := by
    unfold sigma
    module
  rw [halg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (errorConstant_bound i) (Real.exp_pos _).le).trans_eq
    (mul_comm _ _)

/-- Concrete source-noise family at the accepted c=1/2, alpha=1, beta=2. -/
theorem sourceNoise : SourceNoise (1/2) 1 2 (1/2) errorConstant
    (sigma 0 1) (sigma 1 2) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact ⟨sigma_posSemidef 0 (by norm_num) hT,
    sigma_posSemidef 1 (by norm_num) hT,
    sigma_trace 0 1 T, sigma_trace 1 2 T,
    sigma_floor 0 (by norm_num) hT, sigma_floor 1 (by norm_num) hT,
    sigma_error 0 1 T, sigma_error 1 2 T⟩

/-- In particular the accepted preparation interface is nonempty, including
strictly positive constants rather than merely a conditional family. -/
theorem exists_sourceNoise : ∃ kappa K : ℝ, 0 < kappa ∧ 0 < K ∧
    SourceNoise (1/2) 1 2 kappa K (sigma 0 1) (sigma 1 2) :=
  ⟨1/2, errorConstant, by norm_num, errorConstant_pos, sourceNoise⟩


end C149.QubitNoiseWitness
