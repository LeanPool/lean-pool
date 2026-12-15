/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ExactNativeShiftSupport
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ForwardEscape
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SynthesisConcentration
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exponential escape for the actual scalar continuum synthesis window. The printed
band and aperture are used literally. The proof transfers the finite translates
witness directly to the ordinary inverse, not through an assumed unitary binding. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform InnerProductSpace ENNReal Pointwise
namespace C181Broader

/-- Strict bounded-aperture norm deficiency on every actual restricted coefficient. -/
theorem eq10Synthesis_exponential_defect {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R) {F A : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (ma : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L * R)
    (w : Lp ℂ 2 (volume.restrict (eq10CycleBand F))) :
    Real.exp (-(eq10EscapeRate M L) * R)*‖w‖^2 ≤
      ‖w‖^2 - ‖(eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
        (volume.restrict A) w‖^2 := by
  let Q := eq10CycleBand F
  have hQ : MeasurableSet Q := eq10CycleBand_measurable_native hF
  let q := Q.indicator (⇑w)
  have qm : MemLp q 2 volume := (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (Lp.memLp
    w)
  let f := qm.toLp q
  have fq : ⇑f =ᵐ[volume] q := qm.coeFn_toLp
  have fz : ∀ᵐ x ∂volume, x ∉ Q → f x = 0 := by
    filter_upwards [fq] with x hx
    exact fun hn => hx.trans (indicator_of_notMem hn _)
  have nf : ‖f‖ = ‖w‖ := by
    change ‖qm.toLp q‖ = ‖w‖
    rw [Lp.norm_toLp, Lp.norm_def w]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet)
  have floor := eq10TrueBoundedShift_floor hd hM hL hR hP hA ma f (eq10Supported_integrable hF f
    fz) fz
  rw [nf] at floor
  rw [eq10Synthesis_exact_exterior_defect hF ma w]
  exact floor.trans_eq (integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (fun z : ℂ => ‖z‖^2) (Real.fourierInv_congr_ae fq x)))

end C181Broader
