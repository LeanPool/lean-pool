/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalRayleigh
public import LeanPool.FiniteStrictKMSLocality.C113QubitGeometry

/-! DRE13 §6: the actual bounded-local-qubit family, joined to the actual
positive lift, thermal completion, KMS intertwining and normalized Gibbs state.
The CP semigroup, primitivity, noise/diamond bounds and spatial tails are
outside the scope of this file. The Hilbert and harmonic inputs are classical.
-/

@[expose] public section

open Matrix Filter
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical

/-- Square roots of the unnormalized Gibbs weights at inverse temperature four. -/
def mass (N : ℕ) : Basis N → ℝ := C113.gibbsMass 4 (energy (N := N))
/-- The diagonal modular weight defined by the physical chain masses. -/
def modularWeight (N : ℕ) : Op N := C113.modularDiagonal (mass N)
/-- The positive modular lift of the physical amplification intensity. -/
def lift (N : ℕ) : Op N := C113.positiveLift (modularWeight N) (intensity N)
/-- The modularly lifted physical jump after trace centering. -/
def centeredJump (N : ℕ) : Op N := C113.centeredLift (modularWeight N) (intensity N)
/-- The coherent completion associated with the centered physical jump. -/
def centeredCompletion (N : ℕ) : Op N :=
  C113.thermalCompletion (mass N) ((centeredJump N)ᴴ * centeredJump N)
/-- The normalized diagonal Gibbs state at inverse temperature four. -/
def gibbsState (N : ℕ) : Op N := C113.diagonalGibbs 4 (energy (N := N))

lemma mass_pos (N : ℕ) (x : Basis N) : 0 < mass N x := Real.exp_pos _
lemma modularWeight_posDef (N : ℕ) : (modularWeight N).PosDef :=
  C113.modularDiagonal_posDef (mass N) (mass_pos N)

lemma modularWeight_actual_exp (N : ℕ) :
    modularWeight N = NormedSpace.exp ((-2 : ℂ) • hamiltonian N) := by
  rw [hamiltonian_eq_diagonal]
  simpa only [modularWeight, mass, neg_div, Complex.ofReal_ofNat,
    show (-4 / 2 : ℂ) = -2 by norm_num]
    using C113.modularDiagonal_eq_hamiltonian_exp 4 (energy (N := N))

lemma gibbsState_actual_exp (N : ℕ) :
    gibbsState N = ((C113.partitionFunction 4 (energy (N := N)) : ℂ)⁻¹) •
      NormedSpace.exp ((-4 : ℂ) • hamiltonian N) := by
  rw [hamiltonian_eq_diagonal]
  rfl

lemma partitionFunction_actual_trace (N : ℕ) :
    Matrix.trace (NormedSpace.exp ((-4 : ℂ) • hamiltonian N)) =
      (C113.partitionFunction 4 (energy (N := N)) : ℂ) := by
  have hd : (-4 : ℂ) • hamiltonian N =
      Matrix.diagonal (fun x => ((-4 * energy x : ℝ) : ℂ)) := by
    rw [hamiltonian_eq_diagonal]
    ext x y
    by_cases h : x = y
    · subst y
      simp [C113.diagonalHamiltonian]
    · simp [C113.diagonalHamiltonian, h]
  rw [hd, C113.exp_diagonal_real, Matrix.trace_diagonal]
  simp only [C113.partitionFunction, Complex.ofReal_sum]

/-- The normalized Gibbs state is literally exp(-4H)/Tr(exp(-4H)). -/
lemma gibbsState_actual_normalized_exp (N : ℕ) :
    gibbsState N =
      (Matrix.trace (NormedSpace.exp ((-4 : ℂ) • hamiltonian N)))⁻¹ •
        NormedSpace.exp ((-4 : ℂ) • hamiltonian N) := by
  rw [partitionFunction_actual_trace]
  exact gibbsState_actual_exp N

lemma centeredCompletion_gauge (N : ℕ) :
    centeredCompletion N = completion N -
      C113.centeringCorrection (modularWeight N) (intensity N) :=
  C113.positiveLift_centered_completion (mass N) (mass_pos N)
    (modularWeight_posDef N) (intensity_posDef N).posSemidef

lemma centeringCorrection_lt_two (N : ℕ) :
    ‖C113.centeringCorrection (modularWeight N) (intensity N)‖ < 2 :=
  (C113.centeringCorrection_norm_le (modularWeight_posDef N)
    (intensity_posDef N).posSemidef).trans_lt (intensity_norm_lt_two N)

/-- Source (32), with the actual 2^N-dimensional completion and centered positive lift. -/
theorem centeredCompletion_norm_lower (N : ℕ) :
    lowerBound N - 2 ≤ ‖centeredCompletion N‖ := by
  rw [centeredCompletion_gauge]
  have hn := norm_sub_norm_le (completion N)
    (C113.centeringCorrection (modularWeight N) (intensity N))
  have hb := completion_norm_lower N
  have hc := centeringCorrection_lt_two N
  linarith

/-- The exact Gibbs/KMS join has no assumed noise closure or assumed amplification. -/
theorem actual_centered_gibbs_kms (N : ℕ) :
    (lift N)ᴴ * lift N = intensity N ∧
      Matrix.trace (centeredJump N) = 0 ∧
      (completion N).IsHermitian ∧ (centeredCompletion N).IsHermitian ∧
      (∀ X, C113.generator (completion N) (fun _ : Unit => lift N) X =
        C113.generator (centeredCompletion N) (fun _ : Unit => centeredJump N) X) ∧
      (∀ X, C113.generator (centeredCompletion N) (fun _ : Unit => centeredJump N)
          (C113.gamma (modularWeight N) X) =
        C113.gamma (modularWeight N)
          (C113.generatorAdjoint (centeredCompletion N) (fun _ : Unit => centeredJump N) X)) ∧
      (∀ X, Matrix.trace
        (C113.generator (centeredCompletion N) (fun _ : Unit => centeredJump N) X) = 0) ∧
      (gibbsState N).PosDef ∧ Matrix.trace (gibbsState N) = 1 ∧
      C113.generator (centeredCompletion N) (fun _ : Unit => centeredJump N)
        (gibbsState N) = 0 := by
  have h := C113.positive_intensity_centered_kms (mass N) (mass_pos N) (intensity_posDef N)
  dsimp only at h
  obtain ⟨hL, hC, hB, hBc, hGauge, hGen, hAdj, hKMS, hTr, hStat⟩ := h
  have hG := C113.positive_intensity_gibbs_stationary 4 (energy (N := N)) (intensity_posDef N)
  dsimp only at hG
  exact ⟨hL, hC, hB, hBc, hGen, hKMS, hTr, hG⟩

/-- Explicit logarithmic lower bound, using the established harmonic/log inequality. -/
theorem centeredCompletion_log_lower (N : ℕ) :
    (Real.tanh 1 / 4) * (Real.log (N + 1) - 1) - 2 ≤ ‖centeredCompletion N‖ := by
  have hlog := log_add_one_le_harmonic N
  push_cast at hlog
  have hfrac : (N : ℝ) / (N + 1) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr
    linarith
  have hc : 0 < Real.tanh 1 / 4 := div_pos tanh_one_pos (by norm_num)
  apply le_trans _ (centeredCompletion_norm_lower N)
  dsimp only [lowerBound]
  have hm := mul_le_mul_of_nonneg_left (by linarith :
    Real.log (N + 1) - 1 ≤ (harmonic N : ℝ) - (N : ℝ) / (N + 1)) hc.le
  linarith

/-- Norms of the actual centered coherent corrections diverge with qubit count. -/
theorem centeredCompletion_norm_tendsto :
    Filter.Tendsto (fun N : ℕ => ‖centeredCompletion N‖) Filter.atTop Filter.atTop := by
  have hn : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hsub : Filter.Tendsto (fun N : ℕ => Real.log (N + 1) - 1)
      Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_right Filter.atTop (-1) hl
  have hm := hsub.const_mul_atTop (div_pos tanh_one_pos (by norm_num : (0 : ℝ) < 4))
  have hf : Filter.Tendsto
      (fun N : ℕ => (Real.tanh 1 / 4) * (Real.log (N + 1) - 1) - 2)
      Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_right Filter.atTop (-2) hm
  exact Filter.tendsto_atTop_mono centeredCompletion_log_lower hf

end C113Physical
