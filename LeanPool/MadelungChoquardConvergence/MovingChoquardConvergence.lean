/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.MovingAmplitudeBudget
public import LeanPool.MadelungChoquardConvergence.MovingAreaNorm
public import LeanPool.MadelungChoquardConvergence.MovingBondNorms
public import LeanPool.MadelungChoquardConvergence.MovingJointResidual
public import LeanPool.MadelungChoquardConvergence.MovingTemporalCertificate
public import LeanPool.MadelungChoquardConvergence.BoostedWitness
public import LeanPool.SchrodingerPoissonConvergence.ChoquardLiveConvergence

/-! # Moving live Ψ–χ tracking on a fixed slow-time interval -/

@[expose] public section

namespace C19Madelung

open Complex Filter Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
open scoped Topology
noncomputable section

private theorem spatial_input_transfer {h eps D : ℝ} {p q : History} {n : ℕ}
    (h₀ : p n = q n) (h₁ : p (n + 1) = q (n + 1)) (h₂ : p (n + 2) = q (n + 2))
    (H : SlowSpatialReference h eps q n D) : SlowSpatialReference h eps p n D := by
  constructor
  · simpa only [h₁] using H.matterPointwise
  · simpa only [h₁] using H.regulatorPointwise
  · simpa only [h₁] using H.matterBonds
  · simpa only [h₁] using H.regulatorBonds
  · simpa only [h₁] using H.area
  · simpa only [h₁] using H.matterThird
  · simpa only [h₁] using H.regulatorSixth
  · simpa only [matterStepDefect, centerDifference, h₀, h₁, h₂] using H.matterDefect
  · simpa only [regulatorStepDefect, centerDifference, h₀, h₁, h₂] using H.regulatorDefect

private theorem temporal_input_transfer {h eps K A B : ℝ} {z : ℂ} {p q : History} {n : ℕ}
    (h₀ : p n = q n) (h₁ : p (n + 1) = q (n + 1)) (h₂ : p (n + 2) = q (n + 2))
    (H : MovingTemporalBudget h eps z q n K A B) : MovingTemporalBudget h eps z p n K A B := by
  constructor
  · have he : centeredAlignedMean z (fun j => (p j).1) n =
        centeredAlignedMean z (fun j => (q j).1) n := by
      funext i
      simp only [centeredAlignedMean, h₀, h₂]
    rw [he]
    exact H.matterMeanThird
  · simpa only [centeredAlignedMean, h₀, h₂] using H.matterMeanPointwise
  · simpa only [centeredAlignedMean, h₀, h₂] using H.regulatorMeanPointwise
  · simpa only [centeredAlignedMean, h₀, h₁, h₂] using H.matterCentering
  · simpa only [centeredAlignedMean, h₀, h₁, h₂] using H.regulatorCentering
  · have he : centeredAlignedIncrement z (fun j => (p j).1) n =
        centeredAlignedIncrement z (fun j => (q j).1) n := by
      funext i
      simp only [centeredAlignedIncrement, h₀, h₂]
    rw [he]
    exact H.matterChange
  · simpa only [centeredAlignedIncrement, h₀, h₂] using H.regulatorChange

/-- The finite-horizon extension is used only to supply norms of
comparison layers beyond the requested interval. -/
private def comparisonOnWindow (p : History) (N : ℕ) : History := fun n => p (min n (N + 1))

private theorem comparisonOnWindow_eq (p : History) (N n : ℕ) (hn : n ≤ N + 1) :
    comparisonOnWindow p N n = p n := by simp [comparisonOnWindow, Nat.min_eq_left hn]

/-- Launch of the live updates from the first two comparison layers. -/
def launchFromComparison (h : ℝ) (ref : History) : Launch where
  h := h
  p0 := (ref 0).1
  c0 := (ref 0).2
  p1 := (ref 1).1
  c1 := (ref 1).2

/-- Live evolution from the first two moving samples tracks that same
nonzero moving profile for a fixed slow-time horizon. Neither native
equation is replaced during the evolution. -/
theorem live_tracks_moving_choquard {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ limit > 0, ∃ E > 0,
      ∀ {t h : ℝ}, 0 < t → t ≤ limit → 0 < h → h ≤ 1 / 32 →
        h ≤ (b * t) ^ 2 → h ≤ t ^ 3 → ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * (h * t ^ 4) ≤ T →
          let ref := movingChoquardSamples A V freq k h ((b * t) ^ 2) (carrierStep h)
          let live := (launchFromComparison h ref).layer
          (∀ n ≤ N + 1, ∀ i,
            ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ E * t ∧
            ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ E * t) ∧
          ∀ n ≤ N,
            BondBound 2 (fun i => (live (n + 1)).1 i - (ref (n + 1)).1 i) (E * t ^ 5) ∧
            BondBound 2 (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) (E * t ^ 5) := by
  obtain ⟨b₀, hb₀, hb₀₁, hamp⟩ := moving_sample_amplitude_budgets profile k T hT.le
  obtain ⟨J, hJ, hbond⟩ := moving_sample_bond_norms profile k T hT.le
  obtain ⟨G, hG, harea⟩ := moving_sample_area_norm profile k T hT.le
  obtain ⟨D, hD, hdefect⟩ := moving_choquard_joint_l2_residual profile k T hT.le
  obtain ⟨L, hL, htemporal⟩ := moving_samples_temporal_budget profile k T hT.le
  let d := 1 / (1 + J + G)
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := div_le_self (by norm_num) (by linarith)
  have hJd : J * d ≤ 1 := by
    dsimp only [d]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hGd : G * d ≤ 1 := by
    dsimp only [d]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  let b := b₀ * d
  have hb : 0 < b := mul_pos hb₀ hd
  have hb₁ : b ≤ 1 := (mul_le_of_le_one_left hd.le hb₀₁).trans hd₁
  let A0 := max 1 L
  have hA0 : 1 ≤ A0 := le_max_left _ _
  let K0 := 1 + D + L
  have hK0 : 0 < K0 := by dsimp only [K0]; linarith
  let gain := Real.exp (movingWorkRate A0 L * T)
  have hGain : 0 < gain := Real.exp_pos _
  obtain ⟨cut, hcut, hsmallMesh⟩ := small_mesh_absorbs_amplification K0 gain hK0 hGain
  let limit := min 1 cut
  refine ⟨b, hb, hb₁, limit, lt_min zero_lt_one hcut, 15 * (K0 * gain), (by positivity), ?_⟩
  intro t h ht htlim hh hhStep hhd hht N hN p live
  let δ := b * t
  let z := carrierStep h
  let q := comparisonOnWindow p N
  let launch := launchFromComparison h q
  have ht₁ : t ≤ 1 := htlim.trans (min_le_left _ _)
  have hδ : 0 < δ := mul_pos hb ht
  have hδt : δ ≤ t := mul_le_of_le_one_left ht.le hb₁
  have hδ₁ : δ ≤ 1 := hδt.trans ht₁
  have hstep : h ≤ t ^ 2 := hhd.trans (pow_le_pow_left₀ hδ.le hδt _)
  have hh₂ := pow_le_pow_left₀ hh.le hhStep 2
  have hstable : 0 ≤ centeredPhaseRateSq h 361 := by unfold centeredPhaseRateSq; nlinarith only
    [hh₂]
  have hz := carrier_exact h hstable
  have hzre : 1 / 2 ≤ z.re := by simp [z, carrierStep, harmonicPhaseStep]; nlinarith only [hh₂]
  have hzim : 4 * h ≤ |z.im| :=
    (show 4 * h ≤ 15 * h by linarith only [hh.le]).trans
      (canonical_carrier_im_lower h hh (hhStep.trans (by norm_num)))
  have hwin (n : ℕ) (hn : n ≤ N + 1) : slowSampleTime h (δ ^ 2) n ≤ T := by
    have h₁ : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have h₂ : (δ ^ 2) ^ 2 ≤ t ^ 4 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ hδ.le hδt _
    simpa only [slowSampleTime] using
      (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ hh.le) (by positivity) (by positivity)).trans hN
  have halg (n : ℕ) (hn : n ≤ N + 1) :
      SpatialBound 3 (p n).1 (t ^ 2 / 4864) ∧
      SpatialBound 6 (fun i => (p n).2 i - 19) 1 ∧
      (∀ i, ‖(p n).1 i‖ ≤ t ^ 4 ∧ ‖(p n).2 i - 19‖ ≤ t ^ 4 / 1216) ∧
      Tendsto (p n).1 cofinite (𝓝 0) ∧ Tendsto (p n).2 cofinite (𝓝 19) := by
    let r := d * t
    have hr : 0 < r := mul_pos hd ht
    have hrt : r ≤ t := mul_le_of_le_one_left ht.le hd₁
    have he : b₀ * r = δ := by dsimp only [r, δ, b]; ring
    have hw : slowSampleTime h ((b₀ * r) ^ 2) n ≤ T := by rw [he]; exact hwin n hn
    obtain ⟨hp₃, _, hc₆, hpoint, hpFar, hcFar⟩ := hamp hr (hrt.trans ht₁) hh.le hz.unit n hw
    simp only [he] at hp₃ hc₆ hpoint hpFar hcFar
    have hp₃' := hp₃.mono (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrt 2) (by norm_num
      : 0 ≤ (4864 : ℝ)))
    refine ⟨hp₃', hc₆, fun i => ⟨(hpoint i).1.trans (pow_le_pow_left₀ hr.le hrt _),
      (hpoint i).2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrt 4) (by norm_num))⟩,
      hpFar, hcFar⟩
  have hDiv (x : ℝ) (hx : 0 ≤ x) (hxd : x * d ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
      x * b ^ j ≤ 1 := by
    have hbd : b ≤ d := mul_le_of_le_one_left hd.le hb₀₁
    have hp : b ^ j ≤ d := (pow_le_pow_left₀ hb.le hbd _).trans
      (by simpa only [pow_one] using pow_le_pow_of_le_one hd.le hd₁ hj)
    exact (mul_le_mul_of_nonneg_left hp hx).trans hxd
  have qLayer (n : ℕ) (hn : n ≤ N + 1) : q n = p n := comparisonOnWindow_eq p N n hn
  have hRef n (hn : n < N) : SlowSpatialReference h (t ^ 2) q n (D * t ^ 9) := by
    have h₀ : n ≤ N + 1 := by omega
    have h₁ : n + 1 ≤ N + 1 := by omega
    have h₂ : n + 2 ≤ N + 1 := by omega
    apply spatial_input_transfer (qLayer n h₀) (qLayer (n + 1) h₁) (qLayer (n + 2) h₂)
    obtain ⟨hp, hc, ha, _, _⟩ := halg (n + 1) h₁
    obtain ⟨hbp, hbc⟩ := hbond hh.le hδ hδ₁ hz.unit (n + 1) (hwin (n + 1) h₁)
    have harea₀ := harea hh.le hδ hδ₁ hz.unit (n + 1) (hwin (n + 1) h₁)
    obtain ⟨hdp, hdc⟩ := hdefect hh hδ hδ₁ hhd hstable n (hwin (n + 1) h₁)
    have he : (t ^ 2) ^ 2 = t ^ 4 := by ring
    have hj : J * δ ^ 4 ≤ t ^ 4 := by
      dsimp only [δ]
      rw [mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg ht.le _) (hDiv J hJ hJd _ (by decide))
    have hg : G * δ ^ 6 ≤ t ^ 4 := by
      dsimp only [δ]
      rw [mul_pow, ← mul_assoc]
      exact (mul_le_of_le_one_left (pow_nonneg ht.le _) (hDiv G hG hGd _ (by decide))).trans
        (pow_le_pow_of_le_one ht.le ht₁ (by decide))
    have hdD : D * δ ^ 9 ≤ D * t ^ 9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδt _) hD
    refine ⟨?_, ?_, ?_, ?_, ?_, hp.mono (div_le_self (sq_nonneg t) (by norm_num)), hc, hdp.mono
      hdD, hdc.mono hdD⟩
    · simpa only [he] using fun i => (ha i).1
    · rw [he]
      exact fun i => (ha i).2.trans (div_le_self (pow_nonneg ht.le _) (by norm_num))
    · rw [he]
      exact fun i => (hbp i).mono hj
    · rw [he]
      exact fun i => (hbc i).mono hj
    · rw [he]
      exact harea₀.mono hg
  have hTime n (hn : n < N) : MovingTemporalBudget h (t ^ 2) z q n (K0 * t ^ 5) A0 L := by
    have h₀ : n ≤ N + 1 := by omega
    have h₁ : n + 1 ≤ N + 1 := by omega
    have h₂ : n + 2 ≤ N + 1 := by omega
    apply temporal_input_transfer (qLayer n h₀) (qLayer (n + 1) h₁) (qLayer (n + 2) h₂)
    have hA n (hn : n ≤ N + 1) : SpatialBound 3 (p n).1 (t ^ 2) :=
      (halg n hn).1.mono (div_le_self (sq_nonneg t) (by norm_num))
    have happ : ∀ j ∈ ({n, n + 2} : Finset ℕ), ∀ i, ‖(p j).1 i‖ ≤ t ^ 4 ∧ ‖(p j).2 i - 19‖ ≤ t ^ 4
      := by
      intro j hj i
      have hj' : j ≤ N + 1 := by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl |
        rfl <;> omega
      obtain ⟨hp, hc⟩ := (halg j hj').2.2.1 i
      exact ⟨hp, hc.trans (div_le_self (pow_nonneg ht.le _) (by norm_num))⟩
    have hb := htemporal hh hδ hδt ht₁ hhd hht hstable n (hwin (n + 1) h₁)
      ⟨hA n h₀, hA (n + 2) h₂⟩ happ (K0 * t ^ 5)
      (mul_le_mul_of_nonneg_right (by dsimp only [K0]; linarith) (pow_nonneg ht.le _))
    exact ⟨hb.matterMeanThird, hb.matterMeanPointwise, hb.regulatorMeanPointwise,
      hb.matterCentering, hb.regulatorCentering,
      hb.matterChange.mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)),
      hb.regulatorChange⟩
  have hinit : launch.layer 0 = q 0 ∧ launch.layer 1 = q 1 := ⟨rfl, rfl⟩
  have hUnclip : launch = launchFromComparison h p := by
    unfold launch launchFromComparison
    rw [qLayer 0 (by omega), qLayer 1 (by omega)]
  have htK : 0 < K0 * t ^ 5 := by positivity
  have hKd : D * t ^ 9 ≤ (t ^ 2) ^ 2 * (K0 * t ^ 5) := by
    rw [show (t ^ 2) ^ 2 * (K0 * t ^ 5) = K0 * t ^ 9 by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K0]; linarith) (pow_nonneg ht.le _)
  have hsmall := hsmallMesh t ht (htlim.trans (min_le_right _ _))
  have hAllAmp j := halg (min j (N + 1)) (min_le_right _ _)
  have hthird (j : ℕ) : SpatialBound 3 (q j).1 (t ^ 2 / 4864) := (hAllAmp j).1
  have hpoint (j : ℕ) (i : CubicSite) : ‖(q j).2 i - 19‖ ≤ (t ^ 2) ^ 2 / 1216 := by
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]
    exact ((hAllAmp j).2.2.1 i).2
  have hfar (j : ℕ) : Tendsto (q j).1 cofinite (𝓝 0) ∧ Tendsto (q j).2 cofinite (𝓝 19) :=
    (hAllAmp j).2.2.2
  have hNslow : (N : ℝ) * (h * (t ^ 2) ^ 2) ≤ T := by
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity : 0 ≤
      h * t ^ 4)).trans hN
  have hNative := launch.moving_slow_window q (t ^ 2) z (carrierFrequency h) hz
    hh hhStep (sq_pos_of_pos ht) (pow_le_one₀ ht.le ht₁) hstep hzre hzim N htK hKd hA0 hL.le
    hNslow hsmall hinit hthird hpoint hfar hRef hTime
  have htrack : ∀ n ≤ N, IncomingEnergyBounds h (t ^ 2) z
      (fun j i => (launch.layer j).1 i - (q j).1 i)
      (fun j i => (launch.layer j).2 i - (q j).2 i) n ((K0 * gain) * t ^ 5) := by
    intro n hn
    rw [show (K0 * gain) * t ^ 5 = K0 * t ^ 5 * gain by ring]
    exact (hNative n hn).1
  constructor
  · intro n hn i
    have H := scaled_pair_error_of_links h t (K0 * gain) ht (by positivity) z launch.layer q N
      hinit.1 htrack n hn i
    simpa only [hUnclip, qLayer n hn] using H
  · intro n hn
    obtain ⟨hp, hc⟩ := incoming_controls_neighbor_error (htrack n hn)
    have hhorizon : n + 1 ≤ N + 1 := by omega
    have hNorm : 5 * ((K0 * gain) * t ^ 5) ≤ 15 * (K0 * gain) * t ^ 5 := by
      have h := mul_nonneg (mul_nonneg hK0.le hGain.le) (pow_nonneg ht.le 5)
      linarith only [h]
    exact ⟨fun d => by simpa only [hUnclip, qLayer (n + 1) hhorizon] using (hp d).mono hNorm,
      fun d => by simpa only [hUnclip, qLayer (n + 1) hhorizon] using (hc d).mono hNorm⟩

/-- One concrete nonzero Choquard profile carries a nonzero current in
the boosted continuum branch and is tracked by the unchanged two-field
native dynamics over the entire fixed slow-time interval. -/
theorem exists_live_moving_choquard {k T : ℝ} (hk : k ≠ 0) (hT : 0 < T) :
    ∃ A V : MacroPoint → ℝ, ∃ freq C : ℝ, StandingWeightedProfile A V freq C ∧
      (∀ τ, (translatedProfile A (boostVelocity k) τ (τ • boostVelocity k)) ^ 2 • boostVelocity k ≠
        0) ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ limit > 0, ∃ E > 0,
        ∀ {t h : ℝ}, 0 < t → t ≤ limit → 0 < h → h ≤ 1 / 32 →
          h ≤ (b * t) ^ 2 → h ≤ t ^ 3 → ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * (h * t ^ 4) ≤ T →
            let ref := movingChoquardSamples A V freq k h ((b * t) ^ 2) (carrierStep h)
            let live := (launchFromComparison h ref).layer
            (∀ n ≤ N + 1, ∀ i,
              ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ E * t ∧
              ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ E * t) ∧
            ∀ n ≤ N,
              BondBound 2 (fun i => (live (n + 1)).1 i - (ref (n + 1)).1 i) (E * t ^ 5) ∧
              BondBound 2 (fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i) (E * t ^ 5) := by
  obtain ⟨a, _, t₀, L, _, C, _, profile, horigin⟩ := choquard_weighted_standing_profile
  have hA : choquardMatterProfile a t₀ 0 ≠ 0 := by rw [horigin]; positivity
  exact ⟨_, _, _, C, profile, fun τ => translating_nonzero_current hA (boostVelocity_ne_zero hk) τ,
    live_tracks_moving_choquard profile k T hT⟩


end
end C19Madelung
