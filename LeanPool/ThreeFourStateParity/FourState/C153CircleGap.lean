/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153CircleFast

public import LeanPool.ThreeFourStateParity.FourState.C153CircleSlow

public import Mathlib.Analysis.Complex.Circle
/-! # Exact equation (21) point gap of the original physical Fourier curve -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Topology Matrix.Norms.Operator Kronecker
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The manuscript's p₁,ₛ; the literal prepared (22) observation, including
outside the circle as a matrix-expression continuation. -/
def physicalOne (s : ℝ≥0) (z : ℂ) : ℂ :=
  jointObserve (familyP s) (NormedSpace.exp (fourStateGenerator s z))

theorem physicalOne_eq_fourier {s : ℝ≥0} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ = 1) :
    physicalOne s z = massFourier z hz (jointLaw s 1) := by
  unfold physicalOne
  simpa only [NNReal.coe_one, Complex.ofReal_one, one_smul] using
    (jointLaw_fourier_eq22 hs 1 hz).symm

theorem physicalOne_factors {s : ℝ≥0} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ = 1) :
    physicalOne s z =
      massFourier z hz (slowLaw 1) * massFourier z hz (fastLaw s (s ^ 3) 1) := by
  rw [physicalOne_eq_fourier hs hz, jointLaw, fourier_conv hz]

theorem physicalOne_atParity {s : ℝ≥0} (hs : 0 < s) :
    physicalOne s (-1) = timeOneParity s :=
  (timeOneParity_eq_observed_generator hs).symm

theorem physicalOne_nonzero {s : ℝ≥0} (hs : 6 ≤ s) {z : ℂ} (hz : ‖z‖ = 1) :
    physicalOne s z ≠ 0 := by
  rw [physicalOne_factors (s_pos_of_six hs) hz]
  exact mul_ne_zero (slow_timeOne_nonzero hz) (fast_timeOne_nonzero hs hz)

private theorem fourStateGenerator_continuous (s : ℝ≥0) :
    Continuous (fourStateGenerator s) := by
  have sf : Continuous (slowGenerator Real.pi) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    cases i <;> cases j <;> unfold slowGenerator <;>
      first | exact continuous_const | exact continuous_const.mul continuous_id
  have ff : Continuous (fastGenerator (s : ℝ) ((s ^ 3 : ℝ≥0) : ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    cases i <;> cases j <;> unfold fastGenerator <;>
      first | exact continuous_const | exact continuous_const.mul continuous_id
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun z : ℂ ↦ slowGenerator Real.pi z i.1 j.1 * (1 : M₂) i.2 j.2 +
    (1 : M₂) i.1 j.1 * fastGenerator (s : ℝ) ((s ^ 3 : ℝ≥0) : ℝ) z i.2 j.2)
  exact ((sf.matrix_elem _ _).mul continuous_const).add (continuous_const.mul (ff.matrix_elem _ _))

theorem physicalOne_continuous (s : ℝ≥0) : Continuous (physicalOne s) := by
  have ho : Continuous (jointObserve (familyP s)) := by
    unfold jointObserve
    fun_prop
  exact ho.comp (NormedSpace.exp_continuous.comp (fourStateGenerator_continuous s))

private theorem slowLaw_timeOne_norm_one : ‖slowLaw 1‖ = 1 := by
  have hp : IsProbabilityMass (slowLaw 1) := by
    rw [slowLaw, ← PathLaw.pushMass_poisson]
    exact ⟨pathMass_nonneg _, total_pathMass _⟩
  calc
    _ = ∑' y : ℤ, ‖slowLaw 1 y‖ := (mass_hasSum_norm _).tsum_eq.symm
    _ = totalLinear (slowLaw 1) := by
      rw [totalLinear_apply]
      exact tsum_congr fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 y)]
    _ = _ := hp.2

theorem slow_timeOne_norm_le_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖massFourier z hz (slowLaw 1)‖ ≤ 1 := by
  simpa only [slowLaw_timeOne_norm_one, mul_one] using
    (massFourier z hz).le_of_opNorm_le (norm_massFourier_le_one hz) (slowLaw 1)

theorem physicalOne_norm_at_I {s : ℝ≥0} (hs : 6 ≤ s) :
    ‖physicalOne s Complex.I‖ ≤ 2 * Real.exp (-(s : ℝ) / 2) := by
  rw [physicalOne_factors (s_pos_of_six hs) norm_I_eq_one, norm_mul]
  exact ((mul_le_mul_of_nonneg_right (slow_timeOne_norm_le_one norm_I_eq_one)
    (norm_nonneg _)).trans_eq
    (one_mul _)).trans (fast_timeOne_norm_at_I hs)

/-- The manuscript's minimum modulus on the entire unit circle. -/
def pointGap (s : ℝ≥0) : ℝ :=
  sInf (Set.range fun z : Circle ↦ ‖physicalOne s z‖)

theorem pointGap_attained (s : ℝ≥0) :
    ∃ z : Circle, pointGap s = ‖physicalOne s z‖ ∧
      ∀ v : Circle, pointGap s ≤ ‖physicalOne s v‖ := by
  have hc : Continuous (fun z : Circle ↦ ‖physicalOne s z‖) :=
    ((physicalOne_continuous s).comp continuous_subtype_val).norm
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hl : IsLeast (Set.range fun z : Circle ↦ ‖physicalOne s z‖) ‖physicalOne s z‖ := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    rintro r ⟨v, rfl⟩
    exact hz (Set.mem_univ v)
  refine ⟨z, hl.csInf_eq, fun v ↦ ?_⟩
  rw [pointGap, hl.csInf_eq]
  exact hl.2 ⟨v, rfl⟩

/-- The exact Fourier-gap inequality in (21), for all printed s≥6. -/
theorem theorem6_point_gap {s : ℝ≥0} (hs : 6 ≤ s) :
    0 < pointGap s ∧ pointGap s ≤ 2 * Real.exp (-(s : ℝ) / 2) := by
  obtain ⟨z, hz, hm⟩ := pointGap_attained s
  let i : Circle := ⟨Complex.I,
    by change Complex.I ∈ Metric.sphere 0 1; rw [Metric.mem_sphere, dist_zero_right, norm_I_eq_one]⟩
  refine ⟨?_, (hm i).trans (physicalOne_norm_at_I hs)⟩
  rw [hz]
  exact norm_pos_iff.mpr (physicalOne_nonzero hs z.norm_coe)

theorem theorem6_point_gap_closes : Tendsto pointGap atTop (𝓝 0) := by
  have hsr : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hr : Tendsto (fun s : ℝ≥0 ↦ -(s : ℝ) / 2) atTop atBot := by
    exact (hsr.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)).congr (by intro s; ring)
  have he := (Real.tendsto_exp_atBot.comp hr).const_mul 2
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ 0) tendsto_const_nhds he
  · filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
    exact (theorem6_point_gap hs).1.le
  · filter_upwards [eventually_ge_atTop (6 : ℝ≥0)] with s hs
    exact (theorem6_point_gap hs).2

end C153.SharpWitness
