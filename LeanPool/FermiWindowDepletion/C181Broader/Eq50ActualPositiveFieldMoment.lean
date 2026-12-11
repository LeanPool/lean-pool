/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularFactorialProduct
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedLawBinomialTransform
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalSpectrumSoftPressure
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnnormalizedCampbellCount
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq50 Actual Positive Field Moment -/

public section
noncomputable section
open Set MeasureTheory C182Fredholm ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

theorem eq50_cycle_finite {d : ℕ} (F : Set (PhysicalSpace d)) (hF : IsCompact F) :
    IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := by
  have twoPi : 0 < 2 * Real.pi := by positivity
  have hCycle : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
    ext p
    change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero twoPi.ne'), inv_inv]
  apply isFiniteMeasure_restrict.mpr
  rw [hCycle]
  exact (hF.smul ((2 * Real.pi)⁻¹ : ℝ)).measure_lt_top.ne

/-- Finite positive-field numerator of the original C181 broader Eq. (50).
The kernel, actual measured count and diagonalization come from the same
physical aperture. No small-eigenvalue tail or large-radius limit is assumed. -/
theorem eq10_actual_positive_count_log_moment {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R w : ℝ} (hR : 1 ≤ R) (hw : 0 ≤ w)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hN : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    let M := ∫ n : ℕ, Real.exp (w * R * (n : ℝ)) ∂ρ
    let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq50_cycle_finite F hF
    let : IsFiniteMeasure (volume.restrict (R • A)) :=
      isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    Integrable (fun n : ℕ => Real.exp (w * R * (n : ℝ))) ρ ∧ 0 < M ∧
    ∃ (I : Type) (b : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (eq10CycleBand F))))
      (eig : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (eig i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eig i ∧ eig i ≤ 1) ∧ Summable eig ∧
      Summable (fun i => Real.log (1 + (Real.exp (w * R)-1) * eig i)) ∧
      Real.log M = (∑' i, Real.log (1 + (Real.exp (w * R)-1) * eig i)) ∧
      0 ≤ Real.log M ∧
      Real.log M ≤ (Real.exp (w * R)-1) * ((volume.real A * volume.real F / (2 * Real.pi)^d) * R^d)
        := by
  classical
  intro ρ M _ _ G
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨I, b, x, eig, _, x01, sx, tx, _⟩ :=
    eq10Synthesis_dilated_spectrum_soft hR0 hF.measurableSet (hA.smul R).measurableSet
  have ownLaw (j : ℕ) : Integrable (fun k : ℕ => (k.choose j : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) =
        coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j :=
    CampbellWindow.pushforward_choose P S (volume.restrict (R • A))
      (eq10AngularCountKernel F) hN law j
  let a := Real.exp (w * R)-1
  have a0 : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw hR0))
  have sat := eq10Angular_factorial_series_spectral_product F b
    (volume.restrict (R • A)) x eig a
  have sa : Summable (fun j : ℕ => ‖a‖^j * ∫ k : ℕ, (k.choose j : ℝ) ∂ρ) := by
    apply sat.1.congr
    intro j
    change ‖a^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j‖ =
      ‖a‖^j * _
    rw [← (ownLaw j).2, Real.norm_of_nonneg a0]
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg a0 j)
      (integral_nonneg fun k => Nat.cast_nonneg (k.choose j)))
  have hExp (n : ℕ) : (1 + a)^n = Real.exp (w * R * (n : ℝ)) := by
    rw [show 1 + a=Real.exp (w * R) by dsimp [a]; ring, ← Real.exp_nat_mul, mul_comm (n : ℝ) (w *
      R)]
  have hsLaw := (eq10FixedLaw_binomial_pgf ρ a (fun j => (ownLaw j).1) sa).tsum_eq
  simp_rw [hExp] at hsLaw
  have hsum :
      (∑' j : ℕ, a^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j) = M :=
        by
    calc
      _ = ∑' j : ℕ, a^j * (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) :=
        tsum_congr (fun j => congrArg (a^j * ·) (ownLaw j).2.symm)
      _ = M := hsLaw
  have prodM : HasProd (fun i => 1 + a * x i) M := by
    have prod := sat.2
    change HasProd (fun i => 1 + a * x i)
      (∑' j : ℕ, a^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j) at prod
    rw [hsum] at prod
    exact prod
  have pos (i : I) : 0 < 1 + a * x i := by
    linarith only [mul_nonneg a0 (x01 i).1]
  have sLog : Summable (fun i => Real.log (1 + a * x i)) :=
    Real.summable_log_one_add_of_summable (sx.mul_left a)
  have hm : M = Real.exp (∑' i, Real.log (1 + a * x i)) :=
    prodM.unique (Real.hasProd_of_hasSum_log pos sLog.hasSum)
  have hM : 0 < M := by rw [hm]; exact Real.exp_pos _
  have intM : Integrable (fun n : ℕ => Real.exp (w * R * (n : ℝ))) ρ := by
    by_contra h
    exact hM.ne' (integral_undef h)
  have q0 (i : I) : 0 ≤ Real.log (1 + a * x i) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg a0 (x01 i).1))
  have qb (i : I) : Real.log (1 + a * x i) ≤ a * x i := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (pos i)
  refine ⟨intM, hM, I, b, x, eig, x01, sx, sLog, ?_, ?_, ?_⟩
  · rw [hm, Real.log_exp]
  · rw [hm, Real.log_exp]
    exact tsum_nonneg q0
  · rw [hm, Real.log_exp]
    calc
      _ ≤ ∑' i, a * x i := sLog.tsum_le_tsum qb (sx.mul_left a)
      _ = a * ∑' i, x i := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left tx a0

end C181Broader
