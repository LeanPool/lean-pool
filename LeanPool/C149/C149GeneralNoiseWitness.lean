/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41FixedOutputUmegaki

/-!
Pure qubit preparations at arbitrary overlap and the quantitative output noise witness.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralNoiseWitness
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki

/-- Complex two-by-two matrices for the qubit preparation and noise witnesses. -/
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

/-- The source's actual pure qubit preparations at arbitrary overlap c. -/
def P (c : ℝ) (i : Fin 2) : Q := purePreparation (canonicalQubitFrame c) i

theorem P_eq (c : ℝ) (i : Fin 2) : P c i =
    canonicalQubitFrame c * (Matrix.diagonal fun j => if j=i then 1 else 0) *
      (canonicalQubitFrame c)ᴴ := rfl

theorem P_trace (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (i : Fin 2) : trace (P c i) = 1 := by
  rw [P_eq]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  fin_cases i <;> norm_num [canonicalQubitFrame, Matrix.diagonal]
  have hs : (Real.sqrt (1-c^2) : ℂ)^2 = 1-(c:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith)
  linear_combination hs

/-- A positive finite constant; sharp norm estimates are unnecessary here. -/
def errorConstant (c : ℝ) : ℝ := ‖(1/2 : ℝ) • (1 : Q) - P c 0‖ +
  ‖(1/2 : ℝ) • (1 : Q) - P c 1‖ + 1

theorem errorConstant_pos (c : ℝ) : 0 < errorConstant c := by
  unfold errorConstant
  positivity

theorem errorConstant_bound (c : ℝ) (i : Fin 2) :
    ‖(1/2 : ℝ) • (1 : Q) - P c i‖ ≤ errorConstant c := by
  have h0 := norm_nonneg ((1/2 : ℝ) • (1 : Q) - P c 0)
  have h1 := norm_nonneg ((1/2 : ℝ) • (1 : Q) - P c 1)
  fin_cases i
  · change ‖(1/2 : ℝ) • (1 : Q) - P c 0‖ ≤ errorConstant c
    unfold errorConstant
    linarith
  · change ‖(1/2 : ℝ) • (1 : Q) - P c 1‖ ≤ errorConstant c
    unfold errorConstant
    linarith

/-- Depolarization of the literal source preparation at rate gamma. -/
def sigma (c : ℝ) (i : Fin 2) (gamma T : ℝ) : Q :=
  (1-Real.exp (-T*gamma)) • P c i + (Real.exp (-T*gamma)/2) • (1 : Q)

theorem sigma_trace (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (i : Fin 2) (gamma T : ℝ) : trace (sigma c i gamma T) = 1 := by
  simp only [sigma, Matrix.trace_add, Matrix.trace_smul, P_trace c hc hc1, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat]
  simp only [Algebra.smul_def, mul_one]
  push_cast
  ring

theorem sigma_posSemidef (c : ℝ) (i : Fin 2) {gamma T : ℝ}
    (hgamma : 0 ≤ gamma) (hT : 0 ≤ T) : (sigma c i gamma T).PosSemidef := by
  have he : Real.exp (-T*gamma) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ((purePreparation_posSemidef _ i).smul (sub_nonneg.mpr he)).add
    (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ Real.exp (-T*gamma)/2))

theorem sigma_floor (c : ℝ) (i : Fin 2) {gamma T : ℝ}
    (hgamma : 0 ≤ gamma) (hT : 0 ≤ T) :
    ((1/2)*Real.exp (-T*gamma)) • (1 : Q) ≤ sigma c i gamma T := by
  have he : Real.exp (-T*gamma) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change (sigma c i gamma T - ((1/2)*Real.exp (-T*gamma)) • (1 : Q)).PosSemidef
  have halg : sigma c i gamma T - ((1/2)*Real.exp (-T*gamma)) • (1 : Q) =
      (1-Real.exp (-T*gamma)) • P c i := by
    unfold sigma
    have heq : Real.exp (-T*gamma)/2 = (1/2)*Real.exp (-T*gamma) := by ring
    rw [heq, add_sub_cancel_right]
  rw [halg]
  exact (purePreparation_posSemidef _ i).smul (sub_nonneg.mpr he)

theorem sigma_error (c : ℝ) (i : Fin 2) (gamma T : ℝ) :
    ‖sigma c i gamma T - P c i‖ ≤ errorConstant c*Real.exp (-T*gamma) := by
  have halg : sigma c i gamma T - P c i =
      Real.exp (-T*gamma) • ((1/2 : ℝ) • (1 : Q) - P c i) := by
    unfold sigma
    module
  rw [halg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (errorConstant_bound c i) (Real.exp_pos _).le).trans_eq
    (mul_comm _ _)

/-- A concrete valid noise family for every source overlap and exponents. -/
theorem sourceNoise (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    SourceNoise c alpha beta (1/2) (errorConstant c)
      (sigma c 0 alpha) (sigma c 1 beta) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact ⟨sigma_posSemidef c 0 ha hT, sigma_posSemidef c 1 hb hT,
    sigma_trace c hc hc1 0 alpha T, sigma_trace c hc hc1 1 beta T,
    sigma_floor c 0 ha hT, sigma_floor c 1 hb hT,
    sigma_error c 0 alpha T, sigma_error c 1 beta T⟩

theorem exists_sourceNoise (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    ∃ kappa K : ℝ, 0 < kappa ∧ 0 < K ∧
      SourceNoise c alpha beta kappa K (sigma c 0 alpha) (sigma c 1 beta) :=
  ⟨1/2,errorConstant c,by norm_num,errorConstant_pos c,sourceNoise c alpha beta hc hc1 ha hb⟩

end C149.GeneralNoiseWitness
