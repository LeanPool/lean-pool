/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Introduced in Vasily Ilin's LeanPool PR #1325 review revision
e19538f82cda038ad2ec24d4e8ad6874699f0a18.
The upstream port appears in gpartin/LeanLorentzInvariance at commit
a0e5f05fb39a14968fe1dbcc4c5116a4c390ee7a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketFrames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Axial boosts of continuum reference momenta -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate

private theorem cone_speed_positive : 0 < LeanDirac.c19ContinuumSpeed := by
  unfold LeanDirac.c19ContinuumSpeed
  positivity

private theorem boost_half_cosh (η : ℝ) :
    Real.cosh (η / 2) ^ 2 + Real.sinh (η / 2) ^ 2 = Real.cosh η := by
  rw [← Real.cosh_two_mul, show 2 * (η / 2) = η by ring]

private theorem boost_half_sinh (η : ℝ) :
    2 * Real.cosh (η / 2) * Real.sinh (η / 2) = Real.sinh η := by
  rw [mul_right_comm, ← Real.sinh_two_mul, show 2 * (η / 2) = η by ring]

/-- The spatial part of the reference boost converted back to lattice wave-vector units. -/
def boostedWaveMomentum (branch : PropagatingBranch) (axis : Fin 3) (η : ℝ)
    (k : LeanDirac.LatticeMomentum) : LeanDirac.LatticeMomentum :=
  fun j => (nativeContinuumBoost axis η (observedMomentum branch k)).2 j /
    LeanDirac.c19ContinuumSpeed

/-- A bound on the output momentum radius for every mode in the input momentum cube. -/
def axialPacketBoostRadius (branch : PropagatingBranch) (r η : ℝ) : ℝ :=
  Real.cosh η * r + |Real.sinh η| *
    (Real.sqrt (branchMassSq branch + 36 * r ^ 2) / LeanDirac.c19ContinuumSpeed)

/-- A single sufficient condition covers every mode in an input cube,
for any of the three native cubical boost axes. -/
theorem boosted_wave_momentum_radius (branch : PropagatingBranch) (axis : Fin 3) (η r : ℝ)
    (k : LeanDirac.LatticeMomentum) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (j : Fin 3) :
    |boostedWaveMomentum branch axis η k j| ≤ axialPacketBoostRadius branch r η := by
  let c := LeanDirac.c19ContinuumSpeed
  let E := Real.sqrt (branchContinuumSq branch k)
  have hc : 0 < c := cone_speed_positive
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hsq (i : Fin 3) : k i ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
  have he : E ≤ Real.sqrt (branchMassSq branch + 36 * r ^ 2) := by
    apply Real.sqrt_le_sqrt
    unfold branchContinuumSq momentumNormSq
    linarith [hsq 0, hsq 1, hsq 2]
  have hm (v : Fin 3) (s : ℝ) (hs : |s| = |Real.sinh η|) :
      |(Real.cosh η * (c * k v) + s * E) / c| ≤ axialPacketBoostRadius branch r η := by
    rw [show (Real.cosh η * (c * k v) + s * E) / c = Real.cosh η * k v + s * (E / c) by
      field_simp]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _), hs, abs_of_nonneg (div_nonneg hE hc.le)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hk v) (Real.cosh_pos _).le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hc.le) (abs_nonneg _))
  have hminus (v : Fin 3) :
      |(Real.cosh η * (c * k v) - Real.sinh η * E) / c| ≤ axialPacketBoostRadius branch r η := by
    simpa [sub_eq_add_neg] using hm v (-Real.sinh η) (abs_neg _)
  have hrest (v : Fin 3) : |(c * k v) / c| ≤ axialPacketBoostRadius branch r η := by
    rw [mul_div_cancel_left₀ (k v) hc.ne']
    have h := mul_le_mul_of_nonneg_right (Real.one_le_cosh η) hr
    unfold axialPacketBoostRadius
    linarith [hk v, mul_nonneg (abs_nonneg (Real.sinh η))
      (div_nonneg (Real.sqrt_nonneg (branchMassSq branch + 36 * r ^ 2)) hc.le)]
  have hplus (v : Fin 3) := hm v (Real.sinh η) rfl
  fin_cases axis <;> fin_cases j <;>
    simp only [boostedWaveMomentum, nativeContinuumBoost, observedMomentum,
      LeanDirac.covariantObservableFiniteBoostMomentum, boost_half_sinh, boost_half_cosh] <;>
    first | exact hrest 0 | exact hrest 1 | exact hrest 2 |
      exact hplus 2 | exact hminus 1 | exact hminus 0

private theorem momentum_reference_shell (branch : PropagatingBranch)
    (k : LeanDirac.LatticeMomentum) :
    intervalPair (observedMomentum branch k) (observedMomentum branch k) =
      branchMassSq branch := by
  unfold intervalPair observedMomentum
  dsimp only
  rw [← pow_two, Real.sq_sqrt (branch_continuum_nonnegative _ _)]
  unfold branchContinuumSq momentumNormSq
  have h := LeanDirac.c19_continuum_speed_square
  linear_combination - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * h

theorem boosted_wave_momentum_matches_shell (branch : PropagatingBranch) (axis : Fin 3)
    (η : ℝ) (k : LeanDirac.LatticeMomentum) :
    observedMomentum branch (boostedWaveMomentum branch axis η k) =
      nativeContinuumBoost axis η (observedMomentum branch k) := by
  let c := LeanDirac.c19ContinuumSpeed
  let E := Real.sqrt (branchContinuumSq branch k)
  let b := nativeContinuumBoost axis η (observedMomentum branch k)
  let k' := boostedWaveMomentum branch axis η k
  have hc : 0 < c := cone_speed_positive
  have hv (j : Fin 3) : c * k' j = b.2 j := by
    change c * (b.2 j / c) = b.2 j
    field_simp [hc.ne']
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hE2 : E ^ 2 = branchContinuumSq branch k := Real.sq_sqrt (branch_continuum_nonnegative _ _)
  have hps (j : Fin 3) : |c * k j| ≤ E := by
    apply (sq_le_sq₀ (abs_nonneg _) hE).mp
    rw [sq_abs, mul_pow, hE2]
    change LeanDirac.c19ContinuumSpeed ^ 2 * k j ^ 2 ≤ _
    rw [LeanDirac.c19_continuum_speed_square]
    have hm : 0 ≤ branchMassSq branch := by
      cases branch <;> unfold branchMassSq <;> positivity
    have hs : k j ^ 2 ≤ ∑ i : Fin 3, k i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (k i)) (Finset.mem_univ j)
    rw [Fin.sum_univ_three] at hs
    unfold branchContinuumSq momentumNormSq
    linarith only [hm,hs]
  have hS : |Real.sinh η| ≤ Real.cosh η := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq η]
  have hfirst (p s : ℝ) (hp : |p| ≤ E) (hs : |s| = |Real.sinh η|) :
      0 ≤ Real.cosh η * E + s * p := by
    have hp' : -( |Real.sinh η| * E) ≤ s * p := by
      have h : |s * p| ≤ |Real.sinh η| * E := by
        rw [abs_mul, hs]
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      exact (abs_le.mp h).1
    linarith [mul_le_mul_of_nonneg_right hS hE]
  have hb : 0 ≤ b.1 := by
    have hz := hfirst (c * k 2) (Real.sinh η) (hps 2) rfl
    have hy := hfirst (c * k 1) (-Real.sinh η) (hps 1) (abs_neg _)
    have hx := hfirst (c * k 0) (-Real.sinh η) (hps 0) (abs_neg _)
    fin_cases axis <;>
      simp only [b, nativeContinuumBoost, observedMomentum,
        LeanDirac.covariantObservableFiniteBoostEnergy, boost_half_cosh, boost_half_sinh,
        ge_iff_le]
    · exact hz
    · simpa only [Fin.mk_one, sub_eq_add_neg, neg_mul] using hy
    · simpa only [sub_eq_add_neg, neg_mul] using hx
  have h := native_boost_preserves_interval_pair axis η
    (observedMomentum branch k) (observedMomentum branch k)
  rw [momentum_reference_shell] at h
  have h' := momentum_reference_shell branch k'
  have hb2 : b.1 ^ 2 = branchContinuumSq branch k' := by
    unfold intervalPair at h h'
    change b.1 * b.1 - b.2 0 * b.2 0 - b.2 1 * b.2 1 - b.2 2 * b.2 2 = _ at h
    simp only [observedMomentum] at h'
    change Real.sqrt (branchContinuumSq branch k') * Real.sqrt (branchContinuumSq branch k') -
      (c * k' 0) * (c * k' 0) - (c * k' 1) * (c * k' 1) - (c * k' 2) * (c * k' 2) = _ at h'
    rw [← pow_two, Real.sq_sqrt (branch_continuum_nonnegative _ _), hv, hv, hv] at h'
    linarith only [h,h']
  apply Prod.ext
  · exact ((Real.sqrt_eq_iff_eq_sq (branch_continuum_nonnegative _ _) hb).2 hb2.symm)
  · funext j
    exact hv j

/-- The lattice-coordinate axial momentum of a massive rest mode after a reference boost. -/
def axialRestBoostMomentum (η : ℝ) : ℝ :=
  chi0 * Real.sinh η / LeanDirac.c19ContinuumSpeed

theorem axial_rest_boost_on_mass_shell (η : ℝ) :
    nativeContinuumBoost 0 η (observedMomentum .matter (axialMomentum 0)) =
      observedMomentum .matter (axialMomentum (axialRestBoostMomentum η)) := by
  have hm : 0 < chi0 := by norm_num [chi0]
  have he : Real.sqrt (branchContinuumSq .matter (axialMomentum 0)) = chi0 := by
    simpa [branchContinuumSq, branchMassSq, axialMomentum, momentumNormSq, Matrix.head_cons,
      Matrix.tail_cons] using Real.sqrt_sq hm.le
  have hk : boostedWaveMomentum .matter 0 η (axialMomentum 0) =
      axialMomentum (axialRestBoostMomentum η) := by
    funext j
    unfold boostedWaveMomentum nativeContinuumBoost observedMomentum
    simp only [he, LeanDirac.covariantObservableFiniteBoostMomentum]
    fin_cases j <;>
      simp [axialMomentum, boost_half_sinh, axialRestBoostMomentum, mul_comm]
  rw [← hk]
  exact (boosted_wave_momentum_matches_shell .matter 0 η (axialMomentum 0)).symm

end
end LeanLorentz
