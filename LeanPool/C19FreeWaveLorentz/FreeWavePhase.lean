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

public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion

/-! # Free light and matter phase budgets using the exact centered law -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate BigOperators

private theorem momentum_norm_band (k : LeanDirac.LatticeMomentum)
    (r : ℝ) (hk : ∀ j, |k j| ≤ r) : momentumNormSq k ≤ 3 * r ^ 2 := by
  have hs (j : Fin 3) : k j ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk j) 2
  unfold momentumNormSq
  linarith [hs 0, hs 1, hs 2]

/-- Spatial and temporal errors have opposite signs. This avoids adding
their absolute bounds when estimating the centered phase. -/
theorem centered_chart_squared_bounds {I : Type*} {branch : PropagatingBranch}
    (chart : PacketChart I branch) (i : I) :
    let s := momentumNormSq (chart.k i)
    let ref := branchContinuumSq branch (chart.k i)
    ref - s ^ 2 ≤ (chart.theta i / chart.dt) ^ 2 ∧
      (chart.theta i / chart.dt) ^ 2 ≤ ref + (12 / 121 : ℝ) * chart.dt ^ 2 * ref ^ 2 := by
  let s := momentumNormSq (chart.k i)
  let ref := branchContinuumSq branch (chart.k i)
  let native := branchNativeSq branch (chart.k i)
  let θ := chart.theta i
  let dt := chart.dt
  change ref - s ^ 2 ≤ (θ / dt) ^ 2 ∧ (θ / dt) ^ 2 ≤ ref + (12 / 121 : ℝ) * dt ^ 2 * ref ^ 2
  have hspace : ref - s ^ 2 ≤ native ∧ native ≤ ref := by
    change _ + 12 * s - s ^ 2 ≤ _ + LeanDirac.c19TransportSymbol (chart.k i) ∧
      _ + LeanDirac.c19TransportSymbol (chart.k i) ≤ _ + 12 * s
    exact ⟨by linarith [(transport_quartic_bounds (chart.k i) chart.radius
      chart.radiusNonnegative (chart.band i) chart.radiusSmall).1],
      by linarith [transport_le_quadratic (chart.k i)]⟩
  have hdt : 0 < dt ^ 2 := sq_pos_of_pos chart.dtPositive
  have ht0 : 0 ≤ θ := (chart.lowPhase i).1
  have ht1 : θ ≤ 1 := (chart.lowPhase i).2
  have hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * native := chart.phaseLaw i
  have hlow : dt ^ 2 * native ≤ θ ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hquart : θ ^ 2 - θ ^ 4 / 12 ≤ dt ^ 2 * native := by
    rw [← hlaw]
    exact (centered_bond_quartic_bounds θ (by rwa [abs_of_nonneg ht0])).1
  have ht4 : θ ^ 4 ≤ θ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show θ ^ 2 ≤ 1 by nlinarith) (sq_nonneg θ)
    nlinarith only [h]
  have hn : dt ^ 2 * native ≤ dt ^ 2 * ref := mul_le_mul_of_nonneg_left hspace.2 hdt.le
  have ht2 : θ ^ 2 ≤ (12 / 11 : ℝ) * dt ^ 2 * ref := by linarith
  have ht4' : θ ^ 4 ≤ (12 / 11 : ℝ) ^ 2 * (dt ^ 2) ^ 2 * ref ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg θ) ht2 2
    nlinarith only [h]
  rw [div_pow]
  constructor
  · apply (le_div_iff₀ hdt).2
    exact (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hspace.1 hdt.le).trans hlow)
  · apply (div_le_iff₀ hdt).2
    nlinarith only [hquart, hn, ht4']

private theorem two_nonnegative_frequencies {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : d ≤ a + b) (he : |a ^ 2 - b ^ 2| ≤ d * e) (hpos : 0 < d) :
    |a - b| ≤ e := by
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (a - b))
  have hh : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  rw [hh] at h
  exact le_of_mul_le_mul_right (by simpa only [mul_comm d e] using h.trans he) hpos

/-- The light estimate remains valid at zero momentum and scales cubically
in momentum at every admitted nonzero wave number. -/
theorem light_chart_frequency_cubic {I : Type*}
    (chart : PacketChart I .light) (i : I) (hstep : chart.dt ≤ 1 / 4) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq .light (chart.k i))| ≤
      (Real.sqrt (momentumNormSq (chart.k i))) ^ 3 / 6 := by
  let s := momentumNormSq (chart.k i)
  let a := chart.theta i / chart.dt
  let b := Real.sqrt (branchContinuumSq .light (chart.k i))
  let q := Real.sqrt s
  have hs : 0 ≤ s := by unfold s momentumNormSq; positivity
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha : 0 ≤ a := div_nonneg (chart.lowPhase i).1 chart.dtPositive.le
  have href : branchContinuumSq .light (chart.k i) = 12 * s := by
    simp [branchContinuumSq, branchMassSq, s]
  have hb2 : b ^ 2 = 12 * s := by unfold b; rw [href, Real.sq_sqrt (by positivity)]
  obtain ⟨hlo,hhi⟩ := centered_chart_squared_bounds chart i
  change branchContinuumSq .light (chart.k i) - s ^ 2 ≤ a ^ 2 at hlo
  change a ^ 2 ≤ branchContinuumSq .light (chart.k i) + _ at hhi
  rw [href] at hlo hhi
  have htime : chart.dt ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ chart.dtPositive.le hstep 2
  have hhi' : a ^ 2 ≤ 12 * s + s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right htime (sq_nonneg s)
    nlinarith only [hhi, h, sq_nonneg s]
  have hsm : s ≤ 3 / 4 := by
    have h := pow_le_pow_left₀ chart.radiusNonnegative
      (show chart.radius ≤ 1 / 2 by linarith [chart.radiusSmall]) 2
    linarith [momentum_norm_band (chart.k i) chart.radius (chart.band i), h]
  have hs2 : s ^ 2 ≤ 3 * s := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hsm), hs]
  have hbq : 3 * q ≤ b := (sq_le_sq₀ (by positivity) hb).mp (by nlinarith only [hb2,hq2,hs])
  have haq : 3 * q ≤ a := (sq_le_sq₀ (by positivity) ha).mp (by nlinarith only [hlo,hs2,hq2])
  by_cases hq0 : q = 0
  · have hszero : s = 0 := by simpa [hq0] using hq2.symm
    have hazero : a = 0 := by nlinarith only [hhi',hszero]
    have hbzero : b = 0 := by nlinarith only [hb2,hszero]
    change |a - b| ≤ q ^ 3 / 6
    simp [hazero,hbzero,hq0]
  · have hpos : 0 < 6 * q := mul_pos (by norm_num) (lt_of_le_of_ne hq (Ne.symm hq0))
    change |a - b| ≤ q ^ 3 / 6
    apply two_nonnegative_frequencies ha hb (by linarith only [haq,hbq]) _ hpos
    have h : |a ^ 2 - b ^ 2| ≤ s ^ 2 := abs_le.mpr ⟨by linarith only [hlo,hb2],
      by linarith only [hhi',hb2]⟩
    convert h using 1
    rw [← hq2]
    ring

/-- The branch-specific centered phase-rate error bound used to compare packet histories. -/
def freeFrequencyEnvelope (branch : PropagatingBranch) (dt r : ℝ) : ℝ :=
  match branch with
  | .light => r ^ 3
  | .matter => max (9 * r ^ 4) (13600 * dt ^ 2) / 38

theorem light_chart_frequency_envelope {I : Type*} (chart : PacketChart I .light)
    (i : I) (hstep : chart.dt ≤ 1 / 4) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq .light (chart.k i))| ≤
      freeFrequencyEnvelope .light chart.dt chart.radius := by
  let s := momentumNormSq (chart.k i)
  let q := Real.sqrt s
  let r := chart.radius
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = s := Real.sq_sqrt (by unfold s momentumNormSq; positivity)
  have hs := momentum_norm_band (chart.k i) r (chart.band i)
  change s ≤ 3 * r ^ 2 at hs
  have hqr : q ≤ 2 * r := (sq_le_sq₀ hq
    (mul_nonneg (by norm_num) chart.radiusNonnegative)).mp
    (by nlinarith only [hq2, hs, sq_nonneg r])
  apply (light_chart_frequency_cubic chart i hstep).trans
  change q ^ 3 / 6 ≤ r ^ 3
  have h : q ^ 3 ≤ s * (2 * r) := by
    calc
      _ = q ^ 2 * q := by ring
      _ ≤ q ^ 2 * (2 * r) := mul_le_mul_of_nonneg_left hqr (sq_nonneg q)
      _ = _ := by rw [hq2]
  have h' := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * r from mul_nonneg (by norm_num) chart.radiusNonnegative)
  nlinarith only [h,h']

theorem matter_chart_frequency_envelope {I : Type*} (chart : PacketChart I .matter)
    (i : I) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq .matter (chart.k i))| ≤
      freeFrequencyEnvelope .matter chart.dt chart.radius := by
  let r := chart.radius
  let dt := chart.dt
  let s := momentumNormSq (chart.k i)
  let a := chart.theta i / dt
  let b := Real.sqrt (branchContinuumSq .matter (chart.k i))
  have hs : 0 ≤ s := by unfold s momentumNormSq; positivity
  have haq : 0 ≤ a := div_nonneg (chart.lowPhase i).1 chart.dtPositive.le
  have hbq : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 361 + 12 * s := by
    unfold b
    rw [Real.sq_sqrt (branch_continuum_nonnegative _ _)]
    norm_num [branchContinuumSq, branchMassSq, chi0, s]
  have hsband := momentum_norm_band (chart.k i) r (chart.band i)
  change s ≤ 3 * r ^ 2 at hsband
  have hsm : s ≤ 3 / 4 := by
    have h := pow_le_pow_left₀ chart.radiusNonnegative
      (show chart.radius ≤ 1 / 2 by linarith [chart.radiusSmall]) 2
    linarith only [hsband,h]
  obtain ⟨hlo,hhi⟩ := centered_chart_squared_bounds chart i
  have href : b ^ 2 = branchContinuumSq .matter (chart.k i) :=
    Real.sq_sqrt (branch_continuum_nonnegative _ _)
  rw [← href] at hlo hhi
  change b ^ 2 - s ^ 2 ≤ a ^ 2 at hlo
  change a ^ 2 ≤ b ^ 2 + (12 / 121 : ℝ) * dt ^ 2 * (b ^ 2) ^ 2 at hhi
  have hlow : (19 : ℝ) ≤ a := (sq_le_sq₀ (by norm_num) haq).mp (by
    nlinarith only [hlo,hb2,hs,mul_nonneg hs (sub_nonneg.mpr hsm)])
  have hrest : (19 : ℝ) ≤ b := (sq_le_sq₀ (by norm_num) hbq).mp (by linarith [hb2,hs])
  have hsp := pow_le_pow_left₀ hs hsband 2
  have htcoef : (b ^ 2) ^ 2 ≤ (370 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg b)
    (by linarith only [hb2,hsm]) 2
  have htime := mul_le_mul_of_nonneg_left htcoef
    (show 0 ≤ (12 / 121 : ℝ) * dt ^ 2 from by positivity)
  have hn : |a ^ 2 - b ^ 2| ≤ max (9 * r ^ 4) (13600 * dt ^ 2) := by
    apply abs_le.mpr
    exact ⟨by nlinarith only [hsp,hlo,le_max_left (9 * r ^ 4) (13600 * dt ^ 2)],
      by nlinarith only [hhi,htime,sq_nonneg dt,le_max_right (9 * r ^ 4) (13600 * dt ^ 2)]⟩
  apply two_nonnegative_frequencies haq hbq (show (38 : ℝ) ≤ a + b by linarith) _ (by norm_num)
  unfold freeFrequencyEnvelope
  change |a ^ 2 - b ^ 2| ≤ 38 * (max (9 * r ^ 4) (13600 * dt ^ 2) / 38)
  exact hn.trans_eq (by ring)

theorem free_chart_frequency_envelope {I : Type*} {branch : PropagatingBranch}
    (chart : PacketChart I branch) (i : I) (hstep : chart.dt ≤ 1 / 4) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq branch (chart.k i))| ≤
      freeFrequencyEnvelope branch chart.dt chart.radius := by
  cases branch
  · exact light_chart_frequency_envelope chart i hstep
  · exact matter_chart_frequency_envelope chart i

/-- Compare two native free packets whose chart steps are at most `1/4` and whose
reference momenta and observation event transform exactly by the given frame steps.
The bound includes each chart's native amplitude discrepancies from the common reference
and the two centered phase errors. -/
theorem free_wave_frame_refinement {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep)
    (hstepA : a.dt ≤ 1 / 4) (hstepB : b.dt ≤ 1 / 4)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum branch (a.k i)))
    (hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + |t| *
        ((∑ i, ‖reference i‖) * freeFrequencyEnvelope branch a.dt a.radius)) +
      ((∑ i, ‖nativeB i - reference i‖) + |t'| *
        ((∑ i, ‖reference i‖) * freeFrequencyEnvelope branch b.dt b.radius)) := by
  let target (chart : PacketChart I branch) (u : ℝ) (y : Fin 3 → ℝ) :=
    phasePacket reference (fun i => spatialPacketPhase (chart.k i) y)
      (fun i => Real.sqrt (branchContinuumSq branch (chart.k i))) u
  have bound (chart : PacketChart I branch) (n : I → ℂ) (u : ℝ) (y : Fin 3 → ℝ)
      (hstep : chart.dt ≤ 1 / 4) :
      ‖chartPacket chart n u y - target chart u y‖ ≤
        (∑ i, ‖n i - reference i‖) + |u| *
          ((∑ i, ‖reference i‖) * freeFrequencyEnvelope branch chart.dt chart.radius) := by
    apply (packet_component_error n reference _ _ _ u).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (free_chart_frequency_envelope chart i hstep) (norm_nonneg _)
  apply two_frame_packet_bound _ _ (target a t x) (target b t' x') _ _
    (bound a nativeA t x hstepA) (bound b nativeB t' x' hstepB)
  unfold target phasePacket
  simp_rw [← observed_phase_eq branch, hmode, hevent, frame_path_preserves_interval]

end
end LeanLorentz
