/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Native
public import LeanPool.C19FieldSectors.NewtonShell.Potential

/-! # Newton's shell theorem for the live C19 clock -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Filter Topology Set MeasureTheory BigOperators
open scoped Stage2 ENNReal
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- At fixed radius, the same shell source is used for every detector. -/
def shellProfile (R a : ℝ) := bodyProfile surface (shellPosition R) R a

/-- Total measured first-order excess energy of the shell source. -/
def shellMass : ℝ := measuredMass (surface.real univ)

/-- The unscaled geometric surface has area 4π, so its limiting nonzero
cavity coefficient is fixed by the reference clock. -/
theorem shell_coefficient : clockCoefficient shellMass = χref⁻¹ := by
  unfold clockCoefficient shellMass measuredMass
  rw [measureReal_def, surface_univ, ENNReal.toReal_ofReal (by positivity)]
  field_simp [background_interior.2.1.ne', Real.pi_ne_zero]

/-- Fractional clock-dent tangent for the shell at a detector's containing cell. -/
def readShell (R : ℝ) (a : ℕ → ℝ) (t n : ℕ) (y : PhysicalSpace) : ℝ :=
  cellDent (shellProfile R (a n)) (a n) t (cellOf (a n) y)

/-- Fractional clock-dent tangent for the same-energy central point comparator. -/
def readPoint (a : ℕ → ℝ) (t n : ℕ) (y : PhysicalSpace) : ℝ :=
  cellDent (pointProfile (surface univ) (a n)) (a n) t (cellOf (a n) y)

variable (a : ℕ → ℝ) (ap : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
include ap mesh

/-- The shell and point comparator both carry the same total measured excess
energy at each spacing and epoch. The normalized masses are positive. -/
theorem matched_measured_mass {R : ℝ} (hR : 0 ≤ R) :
    0 < shellMass ∧ ∀ n,
      (∑ i ∈ cover R (a n), cellEnergy (shellProfile R (a n)) (a n) t i) = shellMass ∧
      (∑ i ∈ cover 0 (a n), cellEnergy (pointProfile (surface univ) (a n)) (a n) t i) =
        shellMass := by
  have hM : 0 < surface.real univ := by
    rw [measureReal_def, surface_univ, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hD := background_interior.2.1
  refine ⟨by unfold shellMass measuredMass; positivity, fun n => ⟨?_, ?_⟩⟩
  · exact measured_mass_every_mesh surface (shellPosition R) (shellPosition_measurable R)
      R (fun x => (shellPosition_norm hR x).le) a ap mesh t n
  · have hw : surface univ ≠ ⊤ := measure_ne_top surface univ
    let : IsFiniteMeasure (pointMeasure (surface univ)) :=
      ⟨by simp [pointMeasure]⟩
    have hh := measured_mass_every_mesh (pointMeasure (surface univ))
      (fun _ => 0) measurable_const 0 (fun _ => norm_zero.le) a ap mesh t n
    change (∑ i ∈ cover 0 (a n), cellEnergy
      (bodyProfile (pointMeasure (surface univ)) (fun _ => 0) 0 (a n)) (a n) t i) = _
    rw [hh, pointMeasure_real_univ]
    rfl

/-- Both comparison histories use the exact V3.7 centered update and are
populated. Each source is considered at sufficiently small strength for its
fixed mesh, with a common clock at spatial infinity. -/
theorem shell_and_point_free {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19)
      (bodyHistory (shellProfile R (a n)) (s / a n)) ∧
      ∀ k, (∀ j, 0 < density ((bodyHistory (shellProfile R (a n)) (s / a n) k).psi j)) ∧
        Tendsto (fun j => V37CycleClockLoad.clock
          (bodyHistory (shellProfile R (a n)) (s / a n) k) j) cofinite (𝓝 (χref / 19))) ∧
    (∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19)
      (bodyHistory (pointProfile (surface univ) (a n)) (s / a n)) ∧
      ∀ k, (∀ j, 0 < density
        ((bodyHistory (pointProfile (surface univ) (a n)) (s / a n) k).psi j)) ∧
        Tendsto (fun j => V37CycleClockLoad.clock
          (bodyHistory (pointProfile (surface univ) (a n)) (s / a n) k) j)
          cofinite (𝓝 (χref / 19))) := by
  have shell := extended_body surface (shellPosition R) (shellPosition_measurable R) R
    (fun x => (shellPosition_norm hR x).le) a ap mesh 0
  let : IsFiniteMeasure (pointMeasure (surface univ)) :=
    ⟨by simp [pointMeasure]⟩
  have point := extended_body (pointMeasure (surface univ)) (fun _ => 0) measurable_const
    0 (fun _ => norm_zero.le) a ap mesh 0
  exact ⟨shell.1 n, point.1 n⟩

/-- The shell clock approaches the derived Newton potential throughout the
separated cavity and exterior. -/
theorem clock_limit {R : ℝ} (hR : 0 < R) (y : PhysicalSpace) (hy : ‖y‖ ≠ R) :
    Tendsto (fun n => readShell R a t n y) atTop
      (𝓝 (clockCoefficient shellMass / max ‖y‖ R)) := by
  have lim := native_clock_limit surface (shellPosition R) (shellPosition_measurable R)
    R (shellPosition_norm hR.le) a ap mesh t y hy
  have equality : clockCoefficient shellMass / max ‖y‖ R =
      clockCoefficient (12 * D / χref) * ∫ x, ‖y - shellPosition R x‖⁻¹ ∂surface := by
    change _ = clockCoefficient (12 * D / χref) * ∫ x, shellKernel R y x ∂surface
    rw [shell_integral hR y hy]
    unfold shellMass clockCoefficient measuredMass
    ring
  rw [equality]
  exact lim

/-- All interior clocks have the same nonzero limiting dent, including those
away from the center. -/
theorem interior_clock {R : ℝ} (hR : 0 < R) (y : PhysicalSpace) (hy : ‖y‖ < R) :
    Tendsto (fun n => readShell R a t n y) atTop (𝓝 (clockCoefficient shellMass / R)) := by
  simpa only [max_eq_right hy.le] using clock_limit a ap mesh t hR y hy.ne

theorem interior_pair {R : ℝ} (hR : 0 < R) (x y : PhysicalSpace) (hx : ‖x‖ < R)
    (hy : ‖y‖ < R) :
    Tendsto (fun n => readShell R a t n x - readShell R a t n y) atTop (𝓝 0) := by
  simpa using (interior_clock a ap mesh t hR x hx).sub (interior_clock a ap mesh t hR y hy)

/-- Every separated exterior detector sees an equal-energy point comparator in
the limit. It is an equality of two native clock limits, each from its own
evolution, at the same detector and spacing. -/
theorem exterior_match {R : ℝ} (hR : 0 < R) (y : PhysicalSpace) (hy : R < ‖y‖) :
    Tendsto (fun n => readShell R a t n y - readPoint a t n y) atTop (𝓝 0) := by
  have hy' := norm_pos_iff.mp (hR.trans hy)
  have hp := point_clock_limit (surface univ) (measure_ne_top surface univ) a ap mesh t y hy'
  have hs := clock_limit a ap mesh t hR y hy.ne'
  rw [max_eq_left hy.le] at hs
  have same : Tendsto (fun n => readPoint a t n y) atTop
      (𝓝 (clockCoefficient shellMass / ‖y‖)) := hp
  simpa using hs.sub same

/-- Newton's shell theorem for the weak V3.7 clock readout on arbitrary positive
refinement meshes. The universal detector conclusions use the same shell
profile and the same equal-energy point profile. -/
theorem newton_shell {R : ℝ} (hR : 0 < R) :
    (∀ x y : PhysicalSpace, ‖x‖ < R → ‖y‖ < R →
      Tendsto (fun n => readShell R a t n x - readShell R a t n y) atTop (𝓝 0)) ∧
    (∀ y : PhysicalSpace, R < ‖y‖ →
      Tendsto (fun n => readShell R a t n y - readPoint a t n y) atTop (𝓝 0)) := by
  exact ⟨interior_pair a ap mesh t hR, exterior_match a ap mesh t hR⟩

end

end LeanEinstein.Stage2.NewtonShell
