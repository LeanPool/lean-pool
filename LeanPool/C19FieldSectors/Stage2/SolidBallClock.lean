/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.SolidBody

/-! # Solid sphere clock response -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Stage2

/-- A positive, independently read energy and the coefficient of its clock
dent. Time is an arbitrary epoch of the free history on each mesh. -/
def SolidBallClock (R : ℝ) (mesh : ℕ → ℝ) (t : ℕ) : Prop :=
  let μ := ballSource R
  let u n := bodyProfile μ (ballPosition R) R (mesh n)
  let M := (12*D/χref)*μ.real univ
  0<M ∧
  (∀ n,∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory (u n) (s/mesh n))) ∧
  Tendsto (fun n => ∑ i ∈ cover R (mesh n),cellEnergy (u n) (mesh n) t i) atTop (𝓝 M) ∧
  (∀ y : PhysicalSpace, Tendsto (fun n => cellDent (u n) (mesh n) t (cellOf (mesh n) y)) atTop
    (𝓝 (∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y-x‖) ∂μ))) ∧
  ∀ y : ℕ → PhysicalSpace, Tendsto (fun n => ‖y n‖) atTop atTop →
    Tendsto (fun n => ‖y n‖ * ∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y n-x‖) ∂μ) atTop
      (𝓝 (M/(4*Real.pi*(12*D))))

theorem massive_ball_clock (R : ℝ) (hR : 0 < R) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) : SolidBallClock R a t := by
  let μ := ballSource R
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((isCompact_closedBall (0:PhysicalSpace) R).measure_lt_top.ne)
  have M : 0<μ.real univ := by
    change 0<((volume.restrict (Metric.closedBall (0:PhysicalSpace) R)) univ).toReal
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hR).ne'
      ((isCompact_closedBall (0:PhysicalSpace) R).measure_lt_top.ne)
  have e := solid_ball_energy_and_tail R hR a ha mesh t
  have posD := background_interior.2.1
  refine ⟨mul_pos (div_pos (mul_pos (by norm_num) posD) (by norm_num)) M,?_,?_,
    (solid_ball R hR a ha mesh t).2.2.2,e.2⟩
  · intro n
    filter_upwards [(solid_ball R hR a ha mesh t).1 n] with s hs using hs.1
  · simpa [μ, MeasureTheory.integral_const, MeasureTheory.measureReal_def] using
      e.1 (fun _ => 1) continuous_const 1 (by simp)

end
end LeanEinstein.Stage2
