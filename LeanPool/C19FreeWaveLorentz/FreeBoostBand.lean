/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.Certificate

/-! # Constructing boosted free packets on the admitted band -/

@[expose] public section

namespace LeanLorentz
noncomputable section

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

/-- Construct the nonnegative principal-frequency chart for an entire axial boost.
The output radius lies in `[0, 1/2]` and contains the whole-packet momentum bound.
The output time step satisfies `0 < dt ≤ 1/40`. The light branch allows zero frequency. -/
theorem construct_axially_boosted_free_chart {I : Type*} {branch : PropagatingBranch}
    (a : PacketChart I branch) (axis : Fin 3) (η radius dt : ℝ)
    (hr : 0 ≤ radius) (hsmall : 2 * radius ≤ 1)
    (hboost : axialPacketBoostRadius branch a.radius η ≤ radius)
    (hdt : 0 < dt) (hstep : dt ≤ 1 / 40) :
    ∃ b : PacketChart I branch, b.radius = radius ∧ b.dt = dt ∧
      ∀ i, observedMomentum branch (b.k i) =
        nativeContinuumBoost axis η (observedMomentum branch (a.k i)) := by
  refine ⟨packetChartOnBand branch (fun i => boostedWaveMomentum branch axis η (a.k i))
    dt radius hdt hstep hr hsmall (fun i j => ?_), rfl, rfl, fun i => ?_⟩
  · exact (boosted_wave_momentum_radius branch axis η a.radius (a.k i)
      a.radiusNonnegative (a.band i) j).trans hboost
  · exact boosted_wave_momentum_matches_shell branch axis η (a.k i)

/-- A concrete nonzero boost that works for every light packet in the
smaller input cube. Its reference dimensionless speed is 3/5. -/
theorem log_two_light_packet_boost {I : Type*} (a : PacketChart I .light)
    (axis : Fin 3) (ha : a.radius ≤ 1 / 8) :
    ∃ b : PacketChart I .light, b.radius = 1 / 2 ∧ b.dt = 1 / 40 ∧
      ∀ i, observedMomentum .light (b.k i) =
        nativeContinuumBoost axis (Real.log 2) (observedMomentum .light (a.k i)) := by
  have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsinh : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hc : 3 ≤ LeanDirac.c19ContinuumSpeed := by
    unfold LeanDirac.c19ContinuumSpeed
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  apply construct_axially_boosted_free_chart a axis (Real.log 2) (1 / 2) (1 / 40)
    (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  unfold axialPacketBoostRadius branchMassSq
  rw [hcosh, hsinh, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), zero_add,
    show 36 * a.radius ^ 2 = (6 * a.radius) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (by norm_num) a.radiusNonnegative)]
  have h := (div_le_iff₀ cone_speed_positive).2
    (show 6 * a.radius ≤ (1 / 4) * LeanDirac.c19ContinuumSpeed by linarith)
  linarith

theorem log_two_reference_speed : Real.tanh (Real.log 2) = 3 / 5 := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

end
end LeanLorentz
