/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.Stage2.BodyContinuum

/-! # Native clock and matched mass -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Filter Topology MeasureTheory Set BigOperators
open scoped Stage2 ENNReal
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- The mass is the sum of cell-energy derivatives, in the owner's measured
weak-source normalization. -/
def measuredMass (s : ℝ) : ℝ := (12 * D / χref) * s

/-- Conversion from measured excess energy to the Newton kernel coefficient. -/
def clockCoefficient (m : ℝ) : ℝ := m / (4 * Real.pi * (12 * D))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The physical cell assignment preserves the total measured mass on every
mesh, at every readout epoch. -/
theorem measured_mass_every_mesh (X : Ω → PhysicalSpace) (hX : Measurable X)
    (R : ℝ) (bounded : ∀ x, ‖X x‖ ≤ R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t n : ℕ) :
    (∑ i ∈ cover R (a n), cellEnergy (bodyProfile μ X R (a n)) (a n) t i) =
      measuredMass (μ.real univ) := by
  classical
  have hcell : Measurable (fun x => cellOf (a n) (X x)) := by
    apply Measurable.of_eval
    intro j
    exact Measurable.floor (((PiLp.continuous_apply 2 _ j).measurable.comp hX).div_const _)
  have history := extended_body μ X hX R bounded a ap mesh t
  simp only [history.2.1]
  rw [← Finset.mul_sum]
  congr 1
  simpa [loadAt] using cell_quadrature μ (fun x => cellOf (a n) (X x))
    hcell (cover R (a n))
    (fun x => in_cover (ap n) (X x) (bounded x)) (fun _ => 1)

/-- A detector separated from a constant-radius body has an integrable
reciprocal distance. The bound depends on the distance to the spherical
surface and stays fixed as the lattice is refined. -/
theorem separated_reciprocal (X : Ω → PhysicalSpace) (hX : Measurable X)
    (R : ℝ) (hRadius : ∀ x, ‖X x‖ = R) (y : PhysicalSpace) (hy : ‖y‖ ≠ R) :
    (∀ x, 0 < ‖y - X x‖) ∧ Integrable (fun x => ‖y - X x‖⁻¹) μ := by
  have hp : 0 < |‖y‖ - R| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hd (x : Ω) : |‖y‖ - R| ≤ ‖y - X x‖ := by
    rw [← hRadius x]
    exact abs_norm_sub_norm_le y (X x)
  refine ⟨fun x => hp.trans_le (hd x), ?_⟩
  have hm : Measurable (fun x => ‖y - X x‖⁻¹) := (measurable_const.sub hX).norm.inv
  apply (integrable_const (|‖y‖ - R|⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_anti₀ hp (hd x)

/-- The source-to-clock handoff for a separated spherical surface. This
statement still exposes the uncomputed continuum integral. -/
theorem native_clock_limit (X : Ω → PhysicalSpace) (hX : Measurable X)
    (R : ℝ) (hRadius : ∀ x, ‖X x‖ = R) (a : ℕ → ℝ) (ap : ∀ n, 0 < a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) (y : PhysicalSpace) (hy : ‖y‖ ≠ R) :
    Tendsto (fun n => cellDent (bodyProfile μ X R (a n)) (a n) t (cellOf (a n) y))
      atTop (𝓝 (clockCoefficient (12 * D / χref) * ∫ x, ‖y - X x‖⁻¹ ∂μ)) := by
  have hs := separated_reciprocal μ X hX R hRadius y hy
  have part := (extended_body μ X hX R (fun x => (hRadius x).le) a ap mesh t).2.2.2
    y (Eventually.of_forall hs.1) hs.2
  convert part using 3
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold clockCoefficient
  ring

/-- A point load with independently specified total measure, at the center of
the same refinement coordinates as the shell. -/
def pointMeasure (w : ℝ≥0∞) : Measure Unit := w • Measure.dirac ()

/-- The native Green profile of a point load placed at the shell center. -/
def pointProfile (w : ℝ≥0∞) (a : ℝ) := bodyProfile (pointMeasure w) (fun _ => 0) 0 a

theorem pointMeasure_real_univ (w : ℝ≥0∞) : (pointMeasure w).real univ = w.toReal := by
  simp [pointMeasure, measureReal_def]

theorem point_clock_limit (w : ℝ≥0∞) (hw : w ≠ ⊤) (a : ℕ → ℝ)
    (ap : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (hy : y ≠ 0) :
    Tendsto (fun n => cellDent (pointProfile w (a n)) (a n) t (cellOf (a n) y))
      atTop (𝓝 (clockCoefficient (measuredMass w.toReal) / ‖y‖)) := by
  let : IsFiniteMeasure (pointMeasure w) := ⟨by simpa [pointMeasure] using lt_top_iff_ne_top.2 hw⟩
  have h := native_clock_limit (pointMeasure w) (fun _ => 0) measurable_const 0
    (fun _ => norm_zero) a ap mesh t y (norm_ne_zero_iff.mpr hy)
  have eq : clockCoefficient (measuredMass w.toReal) / ‖y‖ =
      clockCoefficient (12 * D / χref) *
        (∫ _ : Unit, ‖y - (0 : PhysicalSpace)‖⁻¹ ∂pointMeasure w) := by
    rw [sub_zero, integral_const, pointMeasure_real_univ]
    simp only [smul_eq_mul]
    unfold clockCoefficient measuredMass
    ring
  rw [eq]
  exact h

end

end LeanEinstein.Stage2.NewtonShell
