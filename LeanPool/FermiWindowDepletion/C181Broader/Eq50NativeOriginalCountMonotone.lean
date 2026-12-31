/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50ActualPositiveFieldMoment
import Mathlib.Tactic.Ring

/-! # Eq50 Native Original Count Monotone -/

public section
noncomputable section
open Set MeasureTheory C182Fredholm ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

/-- The canonical original count factorial series before a measured count
law is supplied, with the literal original angular kernel and dilation. -/
@[expose] def eq50NativeOriginalMomentSeries {d : ℕ}
    (A F : Set (PhysicalSpace d)) (w R : ℝ) : ℝ :=
  ∑' j : ℕ, (Real.exp (w * R) - 1)^j *
    coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j

/-- The canonical series is the exponential moment of the same observed
pushforward. This readback works for any real w,R at which the compact
original ordered law is supplied. There is no law assumed at other radii. -/
theorem eq50_native_original_moment_series_eq_count {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (w R : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hN : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    eq50NativeOriginalMomentSeries A F w R =
      ∫ n : ℕ, Real.exp (w * R * (n : ℝ)) ∂(Measure.map (fun ω => (S ω).card) P) := by
  classical
  let H := R • A
  let ρ := Measure.map (fun ω => (S ω).card) P
  let a := Real.exp (w * R) - 1
  have hH : IsCompact H := hA.smul R
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq50_cycle_finite F hF
  let : IsFiniteMeasure (volume.restrict ((1 : ℝ) • H)) := isFiniteMeasure_restrict.mpr (by simpa
    only [one_smul] using hH.measure_lt_top.ne)
  have lawUnit : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict ((1 : ℝ) • H)) (eq10AngularCountKernel F) := by
    simpa only [one_smul, H] using law
  -- Radius one is applied to the already dilated aperture H and changes no
  -- physical kernel, aperture, law, or spectral object.
  have hUnit :=
    eq10_actual_positive_count_log_moment H F hH hF
      (R := 1) (w := 0) le_rfl le_rfl P S hN lawUnit
  obtain ⟨_, _, _, b, x, eig, _, _, _, _, _, _⟩ := hUnit
  have ownLaw (j : ℕ) : Integrable (fun k : ℕ => (k.choose j : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) =
        coefficient (volume.restrict ((1 : ℝ) • H)) (eq10AngularCountKernel F) j :=
    CampbellWindow.pushforward_choose P S (volume.restrict ((1 : ℝ) • H)) (eq10AngularCountKernel
      F) hN lawUnit j
  have sat := eq10Angular_factorial_series_spectral_product F b (volume.restrict ((1 : ℝ) • H)) x
    eig ‖a‖
  have sa : Summable (fun j : ℕ => ‖a‖^j * ∫ k : ℕ, (k.choose j : ℝ) ∂ρ) := by
    apply sat.1.congr
    intro j
    change ‖‖a‖^j * coefficient (volume.restrict ((1 : ℝ) • H)) (eq10AngularCountKernel F) j‖ =
      ‖a‖^j * _
    rw [← (ownLaw j).2]
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg a) j)
      (integral_nonneg fun k => Nat.cast_nonneg (k.choose j)))
  have hExp (n : ℕ) : (1 + a)^n = Real.exp (w * R * (n : ℝ)) := by
    rw [show 1 + a=Real.exp (w * R) by dsimp [a]; ring, ← Real.exp_natCast_mul,
        mul_comm (n : ℝ) (w *
      R)]
  have hsLaw := (eq10FixedLaw_binomial_pgf ρ a (fun j => (ownLaw j).1) sa).tsum_eq
  simp_rw [hExp] at hsLaw
  change (∑' j : ℕ, a^j * coefficient (volume.restrict H) (eq10AngularCountKernel F) j) = _
  calc
    _ = ∑' j : ℕ, a^j * (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) :=
      tsum_congr (fun j => by
        have hj := (ownLaw j).2
        rw [one_smul] at hj
        rw [← hj])
    _ = _ := hsLaw

end C181Broader
