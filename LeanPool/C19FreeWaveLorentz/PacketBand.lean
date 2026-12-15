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

public import LeanPool.C19FreeWaveLorentz.PacketPhase

/-! # Common quantitative propagation bounds for the light and matter branches -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open BigOperators

/-- The massless and massive transverse free branches of the uniform-vacuum tangent. -/
inductive PropagatingBranch where
  | light
  | matter

/-- The squared rest frequency, zero for light and the squared vacuum amplitude for matter. -/
def branchMassSq : PropagatingBranch → ℝ
  | .light => 0
  | .matter => chi0 ^ 2

/-- The squared frequency coefficient of the exact centered recurrence on this branch. -/
def branchNativeSq (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum) : ℝ :=
  branchMassSq branch + LeanDirac.c19TransportSymbol k

/-- The squared reference frequency obtained from the quadratic part of the C19 symbol. -/
def branchContinuumSq (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum) : ℝ :=
  branchMassSq branch + 12 * momentumNormSq k

theorem branch_native_light (k : LeanDirac.LatticeMomentum) :
    branchNativeSq .light k = (vacuumSquaredFrequencies k).2.2 := by
  simp [branchNativeSq, branchMassSq, vacuumSquaredFrequencies]

theorem branch_native_matter (k : LeanDirac.LatticeMomentum) :
    branchNativeSq .matter k = (vacuumSquaredFrequencies k).2.1 := rfl

theorem branch_continuum_nonnegative (branch : PropagatingBranch)
    (k : LeanDirac.LatticeMomentum) : 0 ≤ branchContinuumSq branch k := by
  cases branch <;> unfold branchContinuumSq branchMassSq momentumNormSq <;> positivity

theorem nonnegative_frequency_difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  apply (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).2
  have hab : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |a - b|^2 ≤ |a - b| * (a + b) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = |a ^ 2 - b ^ 2| := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]

/-- A frequency error bound for a mode with a given centered phase increment and momentum radius.
-/
def branchFreqBound (dt θ radius : ℝ) : ℝ :=
  Real.sqrt (40 * radius ^ 4 + (5 / 48 : ℝ) * θ ^ 4 / dt ^ 2)

/-- This bound uses exact centered phase increments. It applies to either
branch on the same momentum band, with no continuum mass selection. -/
theorem branch_frequency_error (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum)
    (dt θ radius : ℝ) (hdt : 0 < dt) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hr : 0 ≤ radius) (hk : ∀ j, |k j| ≤ radius) (hsmall : 2 * radius ≤ 1)
    (hphase : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k) :
    |θ / dt - Real.sqrt (branchContinuumSq branch k)| ≤ branchFreqBound dt θ radius := by
  have hgrid := centered_frequency_error dt θ (branchNativeSq branch k) hdt.ne'
    (by rwa [abs_of_nonneg hθ]) hphase
  have hsp := propagating_spatial_error k radius hr hk hsmall
  have hs : |branchNativeSq branch k - branchContinuumSq branch k| ≤ 40 * radius ^ 4 := by
    cases branch
    · simpa [branchNativeSq, branchContinuumSq, branchMassSq, vacuumSquaredFrequencies] using hsp.2
    · have he : branchNativeSq .matter k - branchContinuumSq .matter k =
          (vacuumSquaredFrequencies k).2.1 - chi0 ^ 2 - 12 * momentumNormSq k := by
        simp [branchNativeSq, branchContinuumSq, branchMassSq, vacuumSquaredFrequencies]
      rw [he]
      exact hsp.1
  have hcont := branch_continuum_nonnegative branch k
  refine (nonnegative_frequency_difference _ _ (div_nonneg hθ hdt.le)
    (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sq_sqrt hcont]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ |(θ / dt) ^ 2 - branchNativeSq branch k| +
        |branchNativeSq branch k - branchContinuumSq branch k| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- Uniform-in-position finite packet estimate in one chart. Finite time
range follows by bounding the absolute time factor. -/
theorem propagating_packet_bound {I : Type*} [Fintype I] (branch : PropagatingBranch)
    (k : I → LeanDirac.LatticeMomentum) (phase theta : I → ℝ) (amplitude : I → ℂ)
    (dt radius t : ℝ) (hdt : 0 < dt) (hr : 0 ≤ radius) (hsmall : 2 * radius ≤ 1)
    (hband : ∀ i j, |k i j| ≤ radius) (htheta : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1)
    (hphase : ∀ i, 2 * (1 - Real.cos (theta i)) = dt ^ 2 * branchNativeSq branch (k i)) :
    ‖phasePacket amplitude phase (fun i => theta i / dt) t -
        phasePacket amplitude phase (fun i => Real.sqrt (branchContinuumSq branch (k i))) t‖ ≤
      |t| * ∑ i, ‖amplitude i‖ * branchFreqBound dt (theta i) radius := by
  apply (phase_packet_error amplitude phase _ _ t).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (branch_frequency_error branch (k i) dt (theta i) radius hdt (htheta i).1 (htheta i).2
      hr (hband i) hsmall (hphase i)) (norm_nonneg _)

end
end LeanLorentz
