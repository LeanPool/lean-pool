/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialTails
public import LeanPool.C19RydbergBinding.LiveFrequencyControl

/-! # The native kinetic contribution of the omitted tail -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open scoped BigOperators ComplexConjugate
noncomputable section

theorem multiply_norm_bound (f : Native.Profile) (hf : BoundedField f)
    (u : L2) (B : ℝ) (hB : 0 ≤ B) (point : ∀ i, Complex.normSq (f i) ≤ B ^ 2) :
    ‖multiply f hf u‖ ≤ B * ‖u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow]
  exact multiply_mass_bound f hf u (B ^ 2) point

/-- The complete finite-spacing scalar trial row is bounded on the
infinite lattice. This includes both variable χ multipliers in the
kinetic term and the full onsite detuning. -/
theorem native_scalar_trial_norm_bound {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (u : L2) (q D : ℝ) (hD : 0 ≤ D) (detune : ∀ i, |matterRate s i - q| ≤ D) :
    ‖scalarTrialDefect bg n u q‖ ≤ (D + 96) * ‖u‖ := by
  let r := radialProfile s
  let m : Native.Profile := fun i => (matterRate s i - q : ℝ)
  have hr (i : CubicSite) : Complex.normSq (r i) ≤ 19 ^ 2 := by
    change Complex.normSq (dentRadius s i : ℂ) ≤ (19 : ℝ) ^ 2
    rw [Complex.normSq_ofReal, ← pow_two]
    exact pow_le_pow_left₀ (by linarith [(bg.radius i).1]) (bg.radius i).2 _
  have hm (i : CubicSite) : Complex.normSq (m i) ≤ D ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (detune i) 2
    rw [sq_abs, pow_two] at h
    simpa only [m, Complex.normSq_ofReal] using h
  let rBound : BoundedField r := ⟨19 ^ 2, by norm_num, hr⟩
  let mBound : BoundedField m := ⟨D ^ 2, sq_nonneg _, hm⟩
  let rU := multiply r rBound u
  let lU := stencilOp rU
  let rLU := multiply r rBound lU
  let mU := multiply m mBound u
  have area : Native.area (rotatingResident s n) r u (0 : L2) = (rU : Native.Profile) := by
    funext i
    change r i * u i - rotatingResident s n i * 0 = r i * u i
    ring
  have eq : scalarTrialDefect bg n u q = mU + (2 / 361 : ℝ) • rLU := by
    apply lp.ext
    funext i
    have law := (packet_response_sites bg n (u, 0) i).1
    change (packetResponse bg n (u, 0)).1 i =
      Native.matter (rotatingResident s n) r u (0 : L2) i - (matterRate s 0 : ℂ) * u i at law
    have radius : Complex.normSq (r i) = dentRadius s i ^ 2 := by
      simp [r, radialProfile, Complex.normSq_ofReal, pow_two]
    have realR : conj (r i) = r i := by simp [r, radialProfile]
    unfold scalarTrialDefect
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul,
      FunLike.coe_add, Pi.add_apply, mU, rLU, multiply_apply, lU, law, Native.matter,
      rotating_resident_density bg n i, radius, realR, area, ← stencil_op_native]
    simp only [m, matterRate, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  have boundR := multiply_norm_bound r rBound u 19 (by norm_num) hr
  have boundL : ‖lU‖ ≤ 48 * ‖rU‖ := stencil_op_norm_bound rU
  have boundRR : ‖rLU‖ ≤ 19 * ‖lU‖ := multiply_norm_bound r rBound lU 19 (by norm_num) hr
  have boundM : ‖mU‖ ≤ D * ‖u‖ := multiply_norm_bound m mBound u D hD hm
  have kinetic : ‖(2 / 361 : ℝ) • rLU‖ ≤ 96 * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 / 361 : ℝ))]
    linarith only [boundR, boundL, boundRR]
  rw [eq]
  exact ((norm_add_le _ _).trans (add_le_add boundM kinetic)).trans_eq (by ring)

/-- Logarithmically expanding resolved radius used to isolate negligible tails. -/
def bindingCutoffRadius (s k : ℝ) : ℝ := (12 / k) * (-Real.log s)

/-- A logarithmically enlarging cutoff makes the exact scalar row of
the deleted tail smaller than the binding scale. The action still
sees every bond, including those meeting the cut surface. -/
theorem native_tail_binding_bound (k : ℝ) (hk : 0 < k) :
    ∃ D ≥ 0, ∀ (s b : ℝ) (bg : PacketSource s) (mesh : k * s ≤ 1) (n : ℕ),
      ‖scalarTrialDefect bg n
        (exteriorRadialSample s k b (bindingCutoffRadius s k) bg.strength.1 hk mesh)
        (trialRate k s)‖ ^ 2 / s ^ 4 ≤
        (D + 96) ^ 2 * (9984 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2 / k ^ 3) * s ^ 2 := by
  obtain ⟨D, hD, h⟩ := radial_trial_uniform_detuning k
  refine ⟨D, hD, fun s b bg mesh n => ?_⟩
  have hs := bg.strength.1
  let v := exteriorRadialSample s k b (bindingCutoffRadius s k) hs hk mesh
  have detuning (i : CubicSite) : |matterRate s i - trialRate k s| ≤ D := by
    rw [abs_sub_comm]
    exact (h s bg i).trans (mul_le_of_le_one_right hD bg.strength.2)
  have force := pow_le_pow_left₀ (norm_nonneg _)
    (native_scalar_trial_norm_bound bg n v (trialRate k s) D hD detuning) 2
  rw [mul_pow] at force
  have tail := exterior_radial_sample_norm s k b (bindingCutoffRadius s k) hs hk mesh
  have decay : Real.exp (-k * bindingCutoffRadius s k / 2) = s ^ 6 := by
    rw [show -k * bindingCutoffRadius s k / 2 = (6 : ℕ) * Real.log s by
      unfold bindingCutoffRadius; push_cast; field_simp [hk.ne']; ring,
      Real.exp_natCast_mul, Real.exp_log hs]
  rw [decay] at tail
  have joined := force.trans (mul_le_mul_of_nonneg_left tail (sq_nonneg (D + 96)))
  refine (div_le_div_of_nonneg_right joined (pow_nonneg hs.le _)).trans_eq ?_
  field_simp [hs.ne']

end
end Rydberg.Quiet
