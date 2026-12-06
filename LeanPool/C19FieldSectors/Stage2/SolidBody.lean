/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.BodyContinuum
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Solid Body -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Set MeasureTheory

/-- A compact ball filled uniformly in physical volume. Outside the ball the
position map may be extended by zero because the source measure vanishes there. -/
def ballSource (R : ℝ) : Measure PhysicalSpace := volume.restrict (Metric.closedBall 0 R)
/-- Physical position within the closed ball, extended by zero outside it. -/
def ballPosition (R : ℝ) (x : PhysicalSpace) : PhysicalSpace := by
  classical
  exact if x ∈ Metric.closedBall (0:PhysicalSpace) R then x else 0

private theorem ball_positions_ae (R : ℝ) :
    ∀ᵐ x ∂(ballSource R), ballPosition R x=x := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Metric.closedBall (0:PhysicalSpace) R)
    Metric.isClosed_closedBall.measurableSet] with x hx
  simp [ballPosition,hx]

private theorem reciprocal_integrable (y : PhysicalSpace) (R : ℝ) :
    Integrable (fun x => ‖y-x‖⁻¹) (ballSource R) := by
  have dim : Module.finrank ℝ PhysicalSpace=3 := by simp [PhysicalSpace]
  have localInv : LocallyIntegrable (fun z : PhysicalSpace => ‖z‖⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (by omega : 1 ≤ Module.finrank ℝ PhysicalSpace)
      (C:=1) (α:=1) (by rw [dim]; norm_num)
    · filter_upwards with x
      simp [Real.rpow_neg_one]
    · fun_prop
  let e := Homeomorph.subLeft y
  have mp : MeasurePreserving e (volume : Measure PhysicalSpace) volume :=
    volume.measurePreserving_sub_left y
  have translated := (locallyIntegrable_map_homeomorph e (μ:=volume)
    (f:=fun z : PhysicalSpace => ‖z‖⁻¹)).1 (mp.map_eq.symm ▸ localInv)
  exact translated.integrableOn_isCompact (isCompact_closedBall 0 R)

private theorem ball_meas (R : ℝ) : Measurable (ballPosition R) := by
  classical
  exact Measurable.ite Metric.isClosed_closedBall.measurableSet measurable_id measurable_const

private theorem ball_bound {R : ℝ} (hR : 0 < R) (x : PhysicalSpace) : ‖ballPosition R x‖ ≤ R := by
  unfold ballPosition
  split_ifs with h
  · simpa using h
  · simpa using hR.le

/-- Every detector, even the centre of an occupied ball, has the same
continuum clock law. Integrability at an interior detector is proved here. -/
theorem solid_ball (R : ℝ) (hR : 0 < R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    let μ := ballSource R
    let u n := bodyProfile μ (ballPosition R) R (a n)
    (∀ n, ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory (u n) (s/a n)) ∧
      ∀ k, (∀ j, 0 < V37Substrate.density ((bodyHistory (u n) (s/a n) k).psi j)) ∧
        Tendsto (fun j => V37CycleClockLoad.clock (bodyHistory (u n) (s/a n) k) j) cofinite (𝓝
          (χref/19))) ∧
    (∀ n i, cellEnergy (u n) (a n) t i = (12*D/χref)*loadAt μ (ballPosition R) (a n) i) ∧
    (∀ n i, FlatClock.L (cellDent (u n) (a n) t) i/(a n)^2 =
       (cellEnergy (u n) (a n) t i/(a n)^3)/(12*D)) ∧
    ∀ y : PhysicalSpace, Tendsto (fun n => cellDent (u n) (a n) t (cellOf (a n) y)) atTop
      (𝓝 (∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y-x‖) ∂μ)) := by
  classical
  intro μ u
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall
    (0:PhysicalSpace) R).measure_lt_top.ne
  have h := extended_body μ _ (ball_meas R) R (ball_bound hR) a ap mesh t
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro y
  have pos : ∀ᵐ x ∂μ, 0 < ‖y-ballPosition R x‖ := by
    filter_upwards [ball_positions_ae R, ae_restrict_of_ae (s:=Metric.closedBall 0 R)
      (volume.ae_ne y)] with x hx hn
    simp [hx,sub_ne_zero.mpr hn.symm]
  have eqn : (fun x => ‖y-x‖⁻¹) =ᵐ[μ] (fun x => ‖y-ballPosition R x‖⁻¹) := by
    filter_upwards [ball_positions_ae R] with x hx; rw [hx]
  have lim := h.2.2.2 y pos ((reciprocal_integrable y R).congr eqn)
  convert lim using 2
  apply integral_congr_ae
  filter_upwards [ball_positions_ae R] with x hx; rw [hx]

/-- The uniform ball's continuum energy measure is native energy per unit volume
times volume restricted to the ball. Its exterior normalization uses exactly its
integrated native mass, for any sequence of directions going to infinity. -/
theorem solid_ball_energy_and_tail (R : ℝ) (hR : 0 < R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    let μ := ballSource R
    let u n := bodyProfile μ (ballPosition R) R (a n)
    (∀ f : PhysicalSpace → ℝ, Continuous f → ∀ B : ℝ, (∀ z, |f z| ≤ B) →
      Tendsto (fun n => ∑ i ∈ cover R (a n), f (a n • vectorOf i)*cellEnergy (u n) (a n) t i)
        atTop (𝓝 ((12*D/χref)*(∫ x, f x ∂μ)))) ∧
    ∀ y : ℕ → PhysicalSpace, Tendsto (fun n => ‖y n‖) atTop atTop →
      Tendsto (fun n => ‖y n‖ * ∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y n-x‖) ∂μ) atTop
        (𝓝 (((12*D/χref)*μ.real univ)/(4*Real.pi*(12*D)))) := by
  intro μ u
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall
    (0:PhysicalSpace) R).measure_lt_top.ne
  constructor
  · intro f hf B bf
    have eqn : (∫ x, f (ballPosition R x) ∂μ) = ∫ x, f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ball_positions_ae R] with x hx; rw [hx]
    have h := continuum_energy μ (ballPosition R) (ball_meas R) R (ball_bound hR) a ap mesh t f
      hf B bf
    simpa only [eqn] using h
  · intro y escape
    apply (total_mass_tail μ (ballPosition R) (ball_meas R) R (ball_bound hR) y escape).congr'
    filter_upwards with n
    congr 1
    apply integral_congr_ae
    filter_upwards [ball_positions_ae R] with x hx; rw [hx]

end
end LeanEinstein.Stage2
