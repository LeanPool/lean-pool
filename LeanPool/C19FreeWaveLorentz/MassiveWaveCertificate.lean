/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
42c525ca70cd0b86e2459a1645851ba2e6a87897.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.FreeWavePhase

/-! # A signed massive-wave phase error on two Lorentz-related charts -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators

/-- Leading centered-time and spatial corrections to the massive reference frequency. -/
def matterFrequencyCorrection (dt : ℝ) (k : LeanDirac.LatticeMomentum) : ℝ :=
  let c := branchContinuumSq .matter k
  (dt ^ 2 * c ^ 2 / 12 - momentumNormSq k ^ 2) / (2 * Real.sqrt c)

/-- Local squared-frequency budget for a single massive mode. -/
def matterSquaredFrequencyBudget (dt : ℝ) (k : LeanDirac.LatticeMomentum) : ℝ :=
  max (momentumNormSq k ^ 2) (13600 * dt ^ 2)

/-- Remainder after subtracting the signed leading massive phase-rate correction. -/
def matterFrequencyCorrectionError (dt : ℝ) (k : LeanDirac.LatticeMomentum) : ℝ :=
  let budget := matterSquaredFrequencyBudget dt k
  (63 * dt ^ 2 * budget + 152000 * dt ^ 4 + momentumNormSq k ^ 3 / 15 +
    (budget / 38) ^ 2) / 38

/-- The rest gap controls the signed expansion of the actual centered phase rate.
The upper bound on the step is the one used by the constructive packet charts. -/
theorem matter_chart_frequency_correction {I : Type*}
    (chart : PacketChart I .matter) (i : I) (hstep : chart.dt ≤ 1 / 40) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq .matter (chart.k i)) -
      matterFrequencyCorrection chart.dt (chart.k i)| ≤
        matterFrequencyCorrectionError chart.dt (chart.k i) := by
  let k := chart.k i
  let s := momentumNormSq k
  let dt := chart.dt
  let θ := chart.theta i
  let a := θ / dt
  let b := Real.sqrt (branchContinuumSq .matter k)
  let u := a ^ 2
  let n := branchNativeSq .matter k
  let d := matterSquaredFrequencyBudget dt k
  let δ := a - b
  have hs : 0 ≤ s := by unfold s momentumNormSq; positivity
  have hsMax : s ≤ 3 / 4 := by
    have hr : chart.radius ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ chart.radiusNonnegative (by linarith [chart.radiusSmall]) 2
    have hk (j : Fin 3) : k j ^ 2 ≤ chart.radius ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (chart.band i j) 2
    unfold s momentumNormSq
    linarith only [hk 0, hk 1, hk 2, hr]
  have hdt : 0 < dt ^ 2 := sq_pos_of_pos chart.dtPositive
  have hdtMax : dt ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := pow_le_pow_left₀ chart.dtPositive.le hstep 2
  have ha : 0 ≤ a := div_nonneg (chart.lowPhase i).1 chart.dtPositive.le
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have href : b ^ 2 = branchContinuumSq .matter k :=
    Real.sq_sqrt (branch_continuum_nonnegative _ _)
  have hb2 : b ^ 2 = 361 + 12 * s := by
    rw [href]
    norm_num [branchContinuumSq, branchMassSq, LeanEinstein.V37Substrate.chi0, s]
  have hbMax : b ^ 2 ≤ 370 := by linarith only [hb2, hsMax]
  have hb4 : (b ^ 2) ^ 2 ≤ (370 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg b) hbMax 2
  obtain ⟨hlo, hhi⟩ := centered_chart_squared_bounds chart i
  change branchContinuumSq .matter k - s ^ 2 ≤ u at hlo
  change u ≤ branchContinuumSq .matter k +
    (12 / 121 : ℝ) * dt ^ 2 * (branchContinuumSq .matter k) ^ 2 at hhi
  rw [← href] at hlo hhi
  have har : 19 ≤ a := (sq_le_sq₀ (by norm_num) ha).mp
    (by nlinarith only [hlo, hb2, hs, mul_nonneg hs (sub_nonneg.mpr hsMax)])
  have hbr : 19 ≤ b := (sq_le_sq₀ (by norm_num) hb).mp (by linarith only [hb2, hs])
  have hud : |u - b ^ 2| ≤ d := by
    have coef : (12 / 121 : ℝ) * (b ^ 2) ^ 2 ≤ 13600 := by linarith only [hb4]
    have time := mul_le_mul_of_nonneg_left coef hdt.le
    have hd1 : s ^ 2 ≤ d := le_max_left _ _
    have hd2 : 13600 * dt ^ 2 ≤ d := le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [hlo, hd1], by nlinarith only [hhi, time, hd2]⟩
  have hδ : |δ| ≤ d / 38 := by
    have hfactor : |δ| * (a + b) = |u - b ^ 2| := by
      rw [show u - b ^ 2 = δ * (a + b) by dsimp [u, δ]; ring,
        abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 38)).2
    exact (mul_le_mul_of_nonneg_left (show (38 : ℝ) ≤ a + b by linarith only [har, hbr])
      (abs_nonneg δ)).trans (hfactor.le.trans hud)
  have hδ2 : δ ^ 2 ≤ (d / 38) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  have huMax : u ≤ 379 := by
    have hprod := mul_le_mul hdtMax hb4 (sq_nonneg (b ^ 2))
      (by norm_num : (0 : ℝ) ≤ (1 / 40) ^ 2)
    nlinarith only [hhi, hprod, hbMax]
  have hsum : 0 ≤ u + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hu4 : |u ^ 2 - (b ^ 2) ^ 2| ≤ 756 * d := by
    rw [show u ^ 2 - (b ^ 2) ^ 2 = (u - b ^ 2) * (u + b ^ 2) by ring,
      abs_mul, abs_of_nonneg hsum, mul_comm (756 : ℝ)]
    exact mul_le_mul hud (by linarith only [huMax, hbMax]) hsum ((abs_nonneg _).trans hud)
  have htime : |dt ^ 2 / 12 * (u ^ 2 - (b ^ 2) ^ 2)| ≤ 63 * dt ^ 2 * d := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ dt ^ 2 / 12)]
    exact (mul_le_mul_of_nonneg_left hu4 (by positivity)).trans_eq (by ring)
  have hspace : |n - (b ^ 2 - s ^ 2)| ≤ s ^ 3 / 15 := by
    rw [href]
    obtain ⟨hl, hh⟩ := transport_quartic_bounds k chart.radius chart.radiusNonnegative
      (chart.band i) chart.radiusSmall
    change 12 * s - s ^ 2 ≤ LeanDirac.c19TransportSymbol k at hl
    change LeanDirac.c19TransportSymbol k ≤ 12 * s - s ^ 2 + s ^ 3 / 15 at hh
    have h : n - (branchContinuumSq .matter k - s ^ 2) =
        LeanDirac.c19TransportSymbol k - (12 * s - s ^ 2) := by
      unfold n branchNativeSq branchContinuumSq
      change _ + _ - (_ + 12 * s - s ^ 2) = _
      ring
    rw [h, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hh]
  have htaylor : |u - n - dt ^ 2 * u ^ 2 / 12| ≤ 152000 * dt ^ 4 := by
    have hθ : |θ| ≤ 1 := by rw [abs_of_nonneg (chart.lowPhase i).1]; exact (chart.lowPhase i).2
    obtain ⟨hl, hh⟩ := centered_bond_quartic_bounds θ hθ
    have hphase : 2 * (1 - Real.cos θ) = dt ^ 2 * n := chart.phaseLaw i
    have hθ2 : θ ^ 2 = dt ^ 2 * u := by
      change θ ^ 2 = dt ^ 2 * (θ / dt) ^ 2
      rw [div_pow, mul_div_cancel₀ _ hdt.ne']
    have hθ4 : θ ^ 4 = (dt ^ 2 * u) ^ 2 := by rw [← hθ2]; ring
    have hθ6 : θ ^ 6 = (dt ^ 2 * u) ^ 3 := by rw [← hθ2]; ring
    rw [hphase, hθ2, hθ4] at hl
    rw [hphase, hθ2, hθ4, hθ6] at hh
    have h₁ : u - n - dt ^ 2 * u ^ 2 / 12 ≤ 0 := (mul_le_mul_iff_of_pos_left hdt).mp
      (by nlinarith only [hl])
    have h₂ : -(dt ^ 4 * u ^ 3 / 360) ≤ u - n - dt ^ 2 * u ^ 2 / 12 :=
      (mul_le_mul_iff_of_pos_left hdt).mp (by nlinarith only [hh])
    have hcube : u ^ 3 ≤ (379 : ℝ) ^ 3 := pow_le_pow_left₀ (sq_nonneg a) huMax 3
    have hscaled := mul_le_mul_of_nonneg_left hcube (show 0 ≤ dt ^ 4 by positivity)
    exact abs_le.mpr ⟨by nlinarith only [h₂, hscaled, show 0 ≤ dt ^ 4 by positivity],
      h₁.trans (by positivity)⟩
  have hid : (2 * b) * (δ - matterFrequencyCorrection dt k) =
      (dt ^ 2 / 12 * (u ^ 2 - (b ^ 2) ^ 2) + (u - n - dt ^ 2 * u ^ 2 / 12)) +
        (n - (b ^ 2 - s ^ 2)) - δ ^ 2 := by
    unfold matterFrequencyCorrection
    change _ * (δ - (dt ^ 2 * (branchContinuumSq .matter k) ^ 2 / 12 - s ^ 2) / (2 * b)) = _
    rw [← href, mul_sub, mul_div_cancel₀ _ (by positivity : 2 * b ≠ 0)]
    dsimp [δ, u]
    ring
  change |δ - matterFrequencyCorrection dt k| ≤ matterFrequencyCorrectionError dt k
  unfold matterFrequencyCorrectionError
  change _ ≤ (63 * dt ^ 2 * d + 152000 * dt ^ 4 + s ^ 3 / 15 + (d / 38) ^ 2) / 38
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 38)).2
  have hp : 0 ≤ 2 * b := by positivity
  have hnorm := mul_le_mul_of_nonneg_right (show (38 : ℝ) ≤ 2 * b by linarith only [hbr])
    (abs_nonneg (δ - matterFrequencyCorrection dt k))
  have hbound : 38 * |δ - matterFrequencyCorrection dt k| ≤
      |(2 * b) * (δ - matterFrequencyCorrection dt k)| := by
    simpa only [abs_mul, abs_of_nonneg hp] using hnorm
  rw [hid] at hbound
  rw [mul_comm |δ - matterFrequencyCorrection dt k| (38 : ℝ)]
  apply hbound.trans
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg δ)]
  exact add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add htime htaylor)) hspace)) hδ2


/-- The modewise phase budget subtracts the signed corrections before taking their absolute
difference. The two remainders still add with their respective observation times. -/
def matterPacketPhaseError {I : Type*} (a b : PacketChart I .matter)
    (t t' : ℝ) (i : I) : ℝ :=
  |t * matterFrequencyCorrection a.dt (a.k i) -
    t' * matterFrequencyCorrection b.dt (b.k i)| +
    (|t| * matterFrequencyCorrectionError a.dt (a.k i) +
      |t'| * matterFrequencyCorrectionError b.dt (b.k i))

/-- Compare free massive packet components at corresponding reference events. The time steps
are positive and at most 1/40. Each chart still satisfies the exact centered phase law.
Both native amplitude discrepancies remain explicit. -/
theorem massive_wave_frame_refinement {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i)))
    (hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + (∑ i, ‖nativeB i - reference i‖)) +
        ∑ i, ‖reference i‖ * matterPacketPhaseError a b t t' i := by
  let phaseA i := spatialPacketPhase (a.k i) x - t * (a.theta i / a.dt)
  let phaseB i := spatialPacketPhase (b.k i) x' - t' * (b.theta i / b.dt)
  have phase_gap (i : I) : |phaseA i - phaseB i| ≤ matterPacketPhaseError a b t t' i := by
    let δA := a.theta i / a.dt - Real.sqrt (branchContinuumSq .matter (a.k i))
    let δB := b.theta i / b.dt - Real.sqrt (branchContinuumSq .matter (b.k i))
    let cA := matterFrequencyCorrection a.dt (a.k i)
    let cB := matterFrequencyCorrection b.dt (b.k i)
    have pair : spatialPacketPhase (a.k i) x -
        t * Real.sqrt (branchContinuumSq .matter (a.k i)) =
      spatialPacketPhase (b.k i) x' - t' * Real.sqrt (branchContinuumSq .matter (b.k i)) := by
      simp_rw [← observed_phase_eq .matter, hmode i, hevent, frame_path_preserves_interval]
    have cancel : phaseA i - phaseB i = -(t * δA - t' * δB) := by
      dsimp only [phaseA, phaseB, δA, δB]
      linear_combination pair
    rw [cancel, abs_neg,
      show t * δA - t' * δB = (t * cA - t' * cB) +
        (t * (δA - cA) - t' * (δB - cB)) by ring]
    unfold matterPacketPhaseError
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (matter_chart_frequency_correction a i hstepA) (abs_nonneg t))
      (mul_le_mul_of_nonneg_left (matter_chart_frequency_correction b i hstepB) (abs_nonneg t'))
  unfold chartPacket phasePacket
  change ‖(∑ i, nativeA i * wavePhase (phaseA i)) -
    (∑ i, nativeB i * wavePhase (phaseB i))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let z := wavePhase (phaseA i)
  let w := wavePhase (phaseB i)
  change ‖nativeA i * z - nativeB i * w‖ ≤
    (‖nativeA i - reference i‖ + ‖nativeB i - reference i‖) +
      ‖reference i‖ * matterPacketPhaseError a b t t' i
  have hz : ‖z‖ = 1 := wave_phase_norm _
  have hw : ‖w‖ = 1 := wave_phase_norm _
  have hzw : ‖z - w‖ ≤ matterPacketPhaseError a b t t' i :=
    (wave_phase_difference _ _).trans (phase_gap i)
  rw [show nativeA i * z - nativeB i * w =
    ((nativeA i - reference i) * z + (reference i - nativeB i) * w) +
      reference i * (z - w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul (reference i)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hzw (norm_nonneg _))
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_mul, norm_mul, hz, hw, mul_one, mul_one, norm_sub_rev (reference i) (nativeB i)])

end


end LeanLorentz
