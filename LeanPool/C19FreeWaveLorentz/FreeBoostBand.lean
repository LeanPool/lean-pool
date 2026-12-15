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

/-- Construct the nonnegative principal-frequency chart for an entire axial boost.
The output radius lies in `[0, 1/2]` and contains the whole-packet momentum bound.
The output time step satisfies `0 < dt ≤ 1/40`. The output reference four-momenta
are the axial boosts of the input reference four-momenta. The light branch allows zero frequency. -/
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
  have hc₀ : 0 < LeanDirac.c19ContinuumSpeed := by linarith only [hc]
  have h := (div_le_iff₀ hc₀).2
    (show 6 * a.radius ≤ (1 / 4) * LeanDirac.c19ContinuumSpeed by linarith)
  linarith

theorem log_two_reference_speed : Real.tanh (Real.log 2) = 3 / 5 := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

end
end LeanLorentz
