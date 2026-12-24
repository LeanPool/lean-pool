/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUpperCellClockPast
public import LeanPool.TwoHarmonicPrice.NativeFreshNoiseConditionalFuture

/-! # Actual stopped future noise and the literal positive-clock reset -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix BoundedContinuousFunction unitInterval

namespace C201.AppendixB

attribute [local instance] upperCellTrajectoryMeasurable

/-- Bundles the recovered scalar drivers into one continuous vector path. -/
def upperCellRecoveredContinuousNoise (L b mprime eps : ℝ) (p : UpperCellTrajectory L) :
    C(ℝ≥0, CellVector) :=
  ⟨fun r i => upperCellRecoveredDriver L b mprime eps i r p,
    continuous_pi fun i => continuous_upperCellRecoveredDriver L b mprime eps i p⟩

theorem measurable_upperCellRecoveredContinuousNoise (L b mprime eps : ℝ) :
    Measurable (upperCellRecoveredContinuousNoise L b mprime eps) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro r
  exact Measurable.of_eval fun i => measurable_upperCellRecoveredDriver L b mprime eps i r

/-- The actual recovered driver increments at the actual inverse clock;
this is defined for every sample as a whole native continuous path. -/
def upperCellStoppedNoise (L b mprime eps : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) : C(ℝ≥0, CellVector) :=
  Path.nativeContinuousFuture (upperCellRecoveredContinuousNoise L b mprime eps p)
    (upperCellInverseTime L ρ hc hρ h p)

@[simp]
theorem upperCellStoppedNoise_eval (L b mprime eps : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h r : ℝ≥0) (p : UpperCellTrajectory L) (i : Fin 2) :
    upperCellStoppedNoise L b mprime eps ρ hc hρ h p r i =
      upperCellRecoveredDriver L b mprime eps i (upperCellInverseTime L ρ hc hρ h p + r) p -
        upperCellRecoveredDriver L b mprime eps i (upperCellInverseTime L ρ hc hρ h p) p :=
  rfl

@[simp]
theorem upperCellStoppedNoise_zero (L b mprime eps : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellStoppedNoise L b mprime eps ρ hc hρ h p 0 = 0 :=
  Path.nativeContinuousFuture_zero _ _

theorem measurable_upperCellStoppedNoise (L : ℝ) (b mprime eps : ℝ)
    (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) :
    Measurable (upperCellStoppedNoise L b mprime eps ρ hc hρ h) :=
  Path.measurable_nativeContinuousFuture.comp
    (((continuous_upperCellInverseTime L ρ hc hρ).comp
          (continuous_const.prodMk continuous_id)).measurable.prodMk
      (measurable_upperCellRecoveredContinuousNoise L b mprime eps))

/-- Actual stopped noise has the same native Wiener law and is independent
of every random variable measurable in the original stopped past. -/
theorem upperCellStoppedNoise_fresh (L : ℝ) [Fact (0 < L)] (b : ℝ) {mprime eps : ℝ}
    (hm : 0 < mprime) (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) {A : Type*} [MeasurableSpace A]
    (a : UpperCellTrajectory L → A)
    (ha :
      @Measurable (UpperCellTrajectory L) A
        (upperCellInverseTime_stopping L b hm he ρ hc hρ h).measurableSpace _ a) :
    IndepFun a (upperCellStoppedNoise L b mprime eps ρ hc hρ h)
        (upperCellClockSourceLaw L ρ b mprime eps) ∧
      HasLaw (upperCellStoppedNoise L b mprime eps ρ hc hρ h)
        (Path.nativeWienerPathLaw (Fin 2)) (upperCellClockSourceLaw L ρ b mprime eps) := by
  let P := upperCellClockSourceLaw L ρ b mprime eps
  let W := upperCellRecoveredDriver L b mprime eps
  let T := upperCellInverseTime L ρ hc hρ h
  have hP : IsProbabilityMeasure P :=
    upperCellClockSourceLaw_probability L ρ hc hρ b mprime eps
  have hd := upperCellRecoveredDriver_data L ρ hc hρ b hm he
  have hNative :=
    Path.native_originalBrownian_boundedStopping_fullFuturePath P
      (fun p : UpperCellTrajectory L => p.1) W measurable_fst
      (measurable_upperCellRecoveredDriver L b mprime eps) hd.1 hd.2.1 hd.2.2 T
      (upperCellInverseTime_stopping L b hm he ρ hc hρ h) (h / c.toNNReal)
      (upperCellInverseTime_bounded_nnreal L ρ hc hρ h)
  have hRead :=
    Path.nativeOriginalBrownianFuturePath_readback P W
      (measurable_upperCellRecoveredDriver L b mprime eps) hd.2.2 T
  have heq :
    (upperCellStoppedNoise L b mprime eps ρ hc hρ h) =ᵐ[P]
      Path.nativeOriginalBrownianFuturePath P W
        (measurable_upperCellRecoveredDriver L b mprime eps) hd.2.2 T := by
    filter_upwards [hRead] with p hp
    apply ContinuousMap.ext
    intro r
    funext i
    exact (hp r i).symm
  have hInd :
    IndepFun a
      (Path.nativeOriginalBrownianFuturePath P W
        (measurable_upperCellRecoveredDriver L b mprime eps) hd.2.2 T)
      P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hNative.1 ha.comap_le)
  exact ⟨hInd.congr (ae_of_all P (fun _ => rfl)) heq.symm, hNative.2.congr heq⟩

/-- Turn any native vector path into two based scalar inputs.  Centering at
zero makes the functional measurable on the entire native CMap space. -/
def upperCellFutureNoisePair (w : C(ℝ≥0, CellVector)) :
    ScalarBrownianPath × ScalarBrownianPath :=
  (⟨⟨fun r => w r 0 - w 0 0, ((continuous_apply 0).comp w.continuous).sub continuous_const⟩,
      by simp⟩,
    ⟨⟨fun r => w r 1 - w 0 1, ((continuous_apply 1).comp w.continuous).sub continuous_const⟩,
      by simp⟩)

theorem measurable_upperCellFutureNoisePair : Measurable upperCellFutureNoisePair := by
  apply Measurable.prodMk
  all_goals
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.2
    intro r
  · exact
      ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval r)).sub
        ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0))
  · exact
      ((measurable_pi_apply 1).comp (ContinuousMap.measurable_eval r)).sub
        ((measurable_pi_apply 1).comp (ContinuousMap.measurable_eval 0))

theorem upperCellFutureNoisePair_stopped (L b mprime eps : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellFutureNoisePair (upperCellStoppedNoise L b mprime eps ρ hc hρ h p) =
      Prod.map (halfLineIncrementShift (upperCellInverseTime L ρ hc hρ h p))
        (halfLineIncrementShift (upperCellInverseTime L ρ hc hρ h p))
        (upperCellRecoveredPair b mprime eps p.2) := by
  apply Prod.ext
  all_goals
    apply Subtype.ext
    apply ContinuousMap.ext
    intro r
  · simp only [upperCellFutureNoisePair, Prod.map_fst, ContinuousMap.coe_mk,
      upperCellStoppedNoise_eval, add_zero, sub_self, sub_zero]
    rfl
  · simp only [upperCellFutureNoisePair, Prod.map_snd, ContinuousMap.coe_mk,
      upperCellStoppedNoise_eval, add_zero, sub_self, sub_zero]
    rfl

/-- The actual shifted physical lift is reconstructed from the actual
stopped whole Brownian future on every sample. -/
theorem upperCellStoppedNoise_reconstructs_shift (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0)
    (p : UpperCellTrajectory L) :
    upperCellDriftedPath b mprime eps
        (upperCellFutureNoisePair (upperCellStoppedNoise L b mprime eps ρ hc hρ h p)) =
      halfLineIncrementShift (upperCellInverseTime L ρ hc hρ h p) p.2 := by
  rw [upperCellFutureNoisePair_stopped, ← upperCellDriftedPath_shift,
    upperCellDriftedPath_recovered b hm he]

/-- The literal complete future leg, restarted at its actual current
torus point and driven by a fresh native whole Brownian path. -/
def upperCellFutureLegFunctional (L b mprime eps : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (yn : UpperCellTorus L × C(ℝ≥0, CellVector)) :
    BasedRealPath CellVector :=
  (torusTrajectoryWindow (upperCellPeriod L) 0 h
      (upperCellTimeChangedTrajectory L ρ hc hρ
        (yn.1, upperCellDriftedPath b mprime eps (upperCellFutureNoisePair yn.2)))).2

theorem measurable_upperCellFutureLegFunctional (L : ℝ) (b mprime eps : ℝ)
    (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) :
    Measurable (upperCellFutureLegFunctional L b mprime eps ρ hc hρ h) :=
  measurable_snd.comp
    ((measurable_torusTrajectoryWindow (upperCellPeriod L) 0 h).comp
      ((measurable_upperCellTimeChangedTrajectory L ρ hc hρ).comp
        (measurable_fst.prodMk
          ((measurable_upperCellDriftedPath b mprime eps).comp
            (measurable_upperCellFutureNoisePair.comp measurable_snd)))))

/-- The exact all-sample clock-reset equation needed for the actual
conditional future kernel, with no new Markov premise. -/
theorem upperCellMidpointFuture_reset (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0)
    (p : UpperCellTrajectory L) :
    torusPathFuture (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p) =
      upperCellFutureLegFunctional L b mprime eps ρ hc hρ h
        (torusPathCenter (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p),
          upperCellStoppedNoise L b mprime eps ρ hc hρ h p) := by
  have hsource :
    (torusPathCenter (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p),
        upperCellDriftedPath b mprime eps
          (upperCellFutureNoisePair (upperCellStoppedNoise L b mprime eps ρ hc hρ h p))) =
      upperCellChangedFlow L ρ hc hρ h p := by
    apply Prod.ext
    · exact upperCellMidpointWindow_center L ρ hc hρ h p
    · exact upperCellStoppedNoise_reconstructs_shift L b hm he ρ hc hρ h p
  change
    _ =
      (torusTrajectoryWindow (upperCellPeriod L) 0 h
          (upperCellTimeChangedTrajectory L ρ hc hρ _)).2
  rw [hsource, upperCellTimeChangedTrajectory_shift, torusTrajectoryWindow_shift]
  exact
    congrArg Prod.snd
      (torusTrajectoryWindow_future (upperCellPeriod L) h
        (upperCellTimeChangedTrajectory L ρ hc hρ p))

end C201.AppendixB
