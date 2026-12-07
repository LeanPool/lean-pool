/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.QuantitativeAlias
public import LeanPool.FixedTargetFourierLimits.NormalizedWitness
public import LeanPool.FixedTargetFourierLimits.ExpRootMultiset
public import LeanPool.FixedTargetFourierLimits.PhysicalSpectralBound
public import LeanPool.FixedTargetFourierLimits.FourierTV
public import LeanPool.FixedTargetFourierLimits.NoisyTargetPMF
public import LeanPool.FixedTargetFourierLimits.PhysicalTimeK

/-! The finite noisy-shift sample estimate of Appendix A.2 for the physical endpoint model. -/

@[expose] public section

namespace C153.PhysicalWitness

open Matrix Polynomial
open C153.FiniteSampleCH C153.LocalTargetLog C153.QuantitativeAlias

/-- The specialized polynomial in the shifted logarithm variable at one node. -/
noncomputable def shiftedCharpolyAt {q R : ℕ} (model : Model q R) (D : ℝ) (m j : ℕ) : ℂ[X] :=
  (model.tilted (node m j) - Matrix.scalar (Fin q) (noisyShift D (nodeAngle m j) : ℂ)).charpoly

private theorem norm_node (m j : ℕ) : ‖node m j‖ = 1 := by
  rw [node, Complex.norm_exp]
  simp

/-- Appendix A.2's (A5) at one finite node, using actual endpoint errors for the
same preparation at every time. The given positive normalization bounds the
specialized coefficient norm, as the source's whole Laurent coefficient norm
does at every unit node. The matrix exponential root multiset is proved with
algebraic multiplicities, including defective generators. -/
theorem normalized_sample_le {q R m N j : ℕ} (model : Model q R)
    (D : ℝ) (hD : 0 ≤ D) (hq : 0 < q) (hj : j < N)
    (hm : 128 * (1 + D) * (q : ℝ) * (N : ℝ) ^ 2 ≤ m) (B e : ℝ)
    (hB_pos : 0 < B) (he : 0 ≤ e)
    (hB : (shiftedCharpolyAt model D m j).sum (fun _ c ↦ ‖c‖) ≤ B)
    (happrox : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      ‖noisyShiftTarget D (node m j) ^ n - model.endpoint (node m j) n‖ ≤ e) :
    ‖(shiftedCharpolyAt model D m j).eval ((nodeAngle m j : ℂ) * Complex.I)‖ / B ≤
      (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1) * e := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let z := node m j
  let A := model.tilted z
  let k := nodeAngle m j
  let a := noisyShift D k
  let v := (k : ℂ) * Complex.I
  let K : ℝ := 16 * (m : ℝ) * q
  have hT : noisyShiftTarget D z = Complex.exp ((a : ℂ) + v) := noisyShiftTarget_node D m j
  have hz : ‖z‖ = 1 := norm_node m j
  have hexp := C153.ExpRootMultiset.charpoly_roots_exp A
  have hroot : ∀ w ∈ (NormedSpace.exp A).charpoly.roots, ‖w‖ ≤ 1 := by
    intro w hw
    obtain ⟨lam, hlam, rfl⟩ :=
      C153.ExpSpectralMapping.matrix_exp_root_lifts A w hw
    have hRe := C153.PhysicalSpectralBound.generator_charpoly_root_re_nonpos model z lam hz
      ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hlam)
    rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hRe
  have hdet : ‖(Matrix.scalar (Fin q) (Complex.exp ((a : ℂ) + v)) -
      NormedSpace.exp A).det‖ ≤ ((2 : ℝ) ^ q - 1) * e := by
    rw [← hT]
    exact C153.FiniteSampleResidual.physical_sample_residual_of_coeff_bound model z
      (noisyShiftTarget D z) e he
      (fun n _ ↦ C153.PhysicalSpectralBound.binomial_coeff_of_semigroup_roots model z hroot n)
      happrox
  have halias : ∀ lam ∈ A.charpoly.roots,
      ‖(a : ℂ) + v - lam‖ ≤
        K * ‖Complex.exp ((a : ℂ) + v) - Complex.exp lam‖ * (1 + ‖lam - a‖) := by
    intro lam hlam
    rw [← hT]
    apply (div_le_iff₀ (by positivity : 0 < 1 + ‖lam - (a : ℂ)‖)).mp
    exact tilted_root_node_norm_sub_div_le model D hD hq hj hm lam
      ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hlam)
  have hnormal := C153.NormalizedWitness.normalized_eval_le_of_exp_roots A (a : ℂ) v B K
    hB_pos (by dsimp [K]; positivity) hB halias hexp
  have hK : 2 * K = 32 * (m : ℝ) * q := by dsimp [K]; ring
  change ‖(A - Matrix.scalar (Fin q) (a : ℂ)).charpoly.eval v‖ / B ≤ _
  rw [← hK]
  exact hnormal.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdet (by dsimp [K]; positivity))

/-- The same sample estimate in total variation for the two exact integer-time
endpoint PMFs. The only remaining witness input is the common coefficient bound. -/
theorem normalized_sample_le_of_tv {q R m N j : ℕ} (model : Model q R)
    (D : ℝ) (hD : 0 ≤ D) (hq : 0 < q) (hj : j < N)
    (hm : 128 * (1 + D) * (q : ℝ) * (N : ℝ) ^ 2 ≤ m) (B E : ℝ)
    (hB_pos : 0 < B) (hE : 0 ≤ E)
    (hB : (shiftedCharpolyAt model D m j).sum (fun _ c ↦ ‖c‖) ≤ B)
    (hTV : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      C153.FourierTV.tvDistance (C153.PhysicalTimeK.physicalTimeLaw model n)
        (C153.NoisyTargetPMF.noisyShiftLaw D hD n) ≤ E) :
    ‖(shiftedCharpolyAt model D m j).eval ((nodeAngle m j : ℂ) * Complex.I)‖ / B ≤
      (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1) * (2 * E) := by
  apply normalized_sample_le model D hD hq hj hm B (2 * E) hB_pos (by positivity) hB
  intro n hn hn0
  have hz := norm_node m j
  rw [← C153.NoisyTargetPMF.noisyShiftLaw_fourier D hD n _ hz,
    ← C153.PhysicalTimeK.physicalTimeLaw_fourier model n _ hz, norm_sub_rev]
  exact (C153.FourierTV.fourier_diff_le_two_tv _ _ _ hz).trans (by linarith [hTV n hn hn0])

end C153.PhysicalWitness
