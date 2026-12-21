/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUpperCellBrownianRecovery

/-! # The actual recovered Brownian drivers under the tilted source law -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix BoundedContinuousFunction

namespace C201.AppendixB

attribute [local instance] upperCellTrajectoryMeasurable

/-- Selects the relative visible or shared transverse path recovered from the lift. -/
def upperCellRecoveredPath (L b mprime eps : ℝ) (i : Fin 2) (p : UpperCellTrajectory L) :
    ScalarBrownianPath :=
  ![(upperCellRecoveredPair b mprime eps p.2).1, (upperCellRecoveredPair b mprime eps p.2).2]
    i

/-- Evaluates the selected recovered noise path at the given time. -/
def upperCellRecoveredDriver (L b mprime eps : ℝ) (i : Fin 2) (t : ℝ≥0)
    (p : UpperCellTrajectory L) : ℝ :=
  (upperCellRecoveredPath L b mprime eps i p).1 t

theorem measurable_upperCellRecoveredPaths (L b mprime eps : ℝ) :
    Measurable
      (fun (p : UpperCellTrajectory L) (i : Fin 2) =>
        upperCellRecoveredPath L b mprime eps i p) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact
      measurable_fst.comp
        ((measurable_upperCellRecoveredPair b mprime eps).comp measurable_snd)
  · exact
      measurable_snd.comp
        ((measurable_upperCellRecoveredPair b mprime eps).comp measurable_snd)

theorem measurable_upperCellRecoveredDriver (L b mprime eps : ℝ) (i : Fin 2) (t : ℝ≥0) :
    Measurable (upperCellRecoveredDriver L b mprime eps i t) :=
  (ContinuousMap.measurable_eval t).comp
    (measurable_subtype_coe.comp
      ((measurable_pi_apply i).comp (measurable_upperCellRecoveredPaths L b mprime eps)))

theorem upperCellRecoveredDriver_zero (L b mprime eps : ℝ) (i : Fin 2)
    (p : UpperCellTrajectory L) : upperCellRecoveredDriver L b mprime eps i 0 p = 0 :=
  (upperCellRecoveredPath L b mprime eps i p).2

theorem continuous_upperCellRecoveredDriver (L b mprime eps : ℝ) (i : Fin 2)
    (p : UpperCellTrajectory L) :
    Continuous (fun t => upperCellRecoveredDriver L b mprime eps i t p) :=
  (upperCellRecoveredPath L b mprime eps i p).1.continuous

theorem upperCellTiltedInitialLaw_probability (L : ℝ) [Fact (0 < L)] (ρ : AddCircle L →ᵇ ℝ)
    {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) :
    IsProbabilityMeasure (upperCellTiltedInitialLaw L ρ) :=
  SpeedChange.normalizedDensityMeasure_probability (upperCellInitialDensity L ρ) hc
    (fun x => hρ (x 1)) (upperCellHaar L)

/-- Native Brownian law and both original independence hypotheses on the
literal physical clock-source sample.  No replacement process is introduced. -/
theorem upperCellRecoveredDriver_data (L : ℝ) [Fact (0 < L)] (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) :
    let P := upperCellClockSourceLaw L ρ b mprime eps
    let W := upperCellRecoveredDriver L b mprime eps
    IndepFun (fun p : UpperCellTrajectory L => p.1) (fun p i t => W i t p) P ∧
      iIndepFun (fun i p t => W i t p) P ∧ (∀ i, IsBrownianReal (W i) P) := by
  let η := upperCellTiltedInitialLaw L ρ
  let B := nativeScalarBrownianPathLaw
  let P := upperCellClockSourceLaw L ρ b mprime eps
  let R (p : UpperCellTrajectory L) := upperCellRecoveredPair b mprime eps p.2
  have hη : IsProbabilityMeasure η := upperCellTiltedInitialLaw_probability L ρ hc hρ
  have hP : IsProbabilityMeasure P :=
    upperCellClockSourceLaw_probability L ρ hc hρ b mprime eps
  have hJoint := upperCellClockSourceLaw_recovery L ρ b hm he
  have hY : HasLaw (fun p : UpperCellTrajectory L => p.1) η P :=
    (measurePreserving_fst (μ := η) (ν := B.prod B)).hasLaw.fun_comp hJoint
  have hR : HasLaw R (B.prod B) P :=
    (measurePreserving_snd (μ := η) (ν := B.prod B)).hasLaw.fun_comp hJoint
  have hInitialR : IndepFun (fun p : UpperCellTrajectory L => p.1) R P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hR).2 hJoint
  let V (p : UpperCellTrajectory L) := fun i => upperCellRecoveredPath L b mprime eps i p
  have hV : HasLaw V (Measure.pi fun _ : Fin 2 => B) P := by
    exact (measurePreserving_finTwoArrow B).symm.hasLaw.fun_comp hR
  have hVi (i : Fin 2) : HasLaw (fun p => V p i) B P :=
    (measurePreserving_eval (fun _ : Fin 2 => B) i).hasLaw.fun_comp hV
  have hIndV : iIndepFun (fun i p => V p i) P := (iIndepFun_iff_hasLaw_pi_pi hVi).2 hV
  let ev (w : ScalarBrownianPath) (t : ℝ≥0) := w.1 t
  have hev : Measurable ev :=
    Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_subtype_coe
  let hAll (p : ScalarBrownianPath × ScalarBrownianPath) (i : Fin 2) (t : ℝ≥0) :=
    ev (![p.1, p.2] i) t
  have hmAll : Measurable hAll :=
    Measurable.of_eval fun i =>
      Measurable.of_eval fun t => by
        fin_cases i
        · exact (measurable_pi_apply t).comp (hev.comp measurable_fst)
        · exact (measurable_pi_apply t).comp (hev.comp measurable_snd)
  refine ⟨hInitialR.comp measurable_id hmAll, hIndV.comp (fun _ => ev) (fun _ => hev), ?_⟩
  intro i
  refine ⟨⟨fun S => ?_⟩, ae_of_all _ (continuous_upperCellRecoveredDriver L b mprime eps i)⟩
  exact (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw S).fun_comp (hVi i)

/-- The actual enlarged original filtration on the recovered original drivers. -/
def upperCellRecoveredFiltration (L b mprime eps : ℝ) :
    Filtration ℝ≥0 (Prod.instMeasurableSpace : MeasurableSpace (UpperCellTrajectory L)) :=
  Path.nativeOriginalDriverFiltration (fun p : UpperCellTrajectory L => p.1)
    (upperCellRecoveredDriver L b mprime eps) measurable_fst
    (measurable_upperCellRecoveredDriver L b mprime eps)

end C201.AppendixB
