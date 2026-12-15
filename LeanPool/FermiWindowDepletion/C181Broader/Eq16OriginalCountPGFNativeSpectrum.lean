/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50ActualPositiveFieldMoment
import Mathlib.Tactic.Ring

/-! # Eq16 Original Count PGF Native Spectrum -/

public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

/-- Literal Eq. (16) on the same ordered-determinantal physical count and
same native compact aperture eigensystem, simultaneously for 0 ≤ z ≤ 1.
No positive pressure, ordinary distributional replacement, or index
enumeration is used. The signed binomial parameter is z - 1. -/
theorem eq16_original_count_pgf_native_spectrum {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 0 ≤ R)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hN : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq50_cycle_finite F hF
    let : IsFiniteMeasure (volume.restrict (R • A)) :=
      isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    ∃ (I : Type) (b : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (eq10CycleBand F))))
      (eig : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (eig i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eig i ∧ eig i ≤ 1) ∧ Summable eig ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        Integrable (fun n : ℕ => z^n) ρ ∧
        HasProd (fun i => (1 - eig i) + z * eig i) (∫ n : ℕ, z^n ∂ρ) := by
  classical
  intro ρ _ _ G
  obtain ⟨I, b, x, eig, _, x01, sx, _, _⟩ :=
    eq10Synthesis_dilated_spectrum_soft hR hF.measurableSet (hA.smul R).measurableSet
  have ownLaw (j : ℕ) : Integrable (fun k : ℕ => (k.choose j : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) =
        coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j :=
    CampbellWindow.pushforward_choose P S (volume.restrict (R • A))
      (eq10AngularCountKernel F) hN law j
  refine ⟨I, b, x, eig, x01, sx, ?_⟩
  intro z hz₀ hz₁
  have hOne : Integrable (fun _ : ℕ => (1 : ℝ)) ρ := by
    simpa only [Nat.choose_zero_right, Nat.cast_one] using (ownLaw 0).1
  have hMeas : Measurable (fun n : ℕ => z^n) := Measurable.of_discrete
  refine ⟨hOne.mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun n => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (pow_nonneg hz₀ n)]
    exact pow_le_one₀ hz₀ hz₁
  let a := z - 1
  have satAbs := eq10Angular_factorial_series_spectral_product F b
    (volume.restrict (R • A)) x eig ‖a‖
  have sa : Summable (fun j : ℕ => ‖a‖^j * ∫ k : ℕ, (k.choose j : ℝ) ∂ρ) := by
    apply satAbs.1.congr
    intro j
    change ‖‖a‖^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j‖ =
      ‖a‖^j * _
    rw [← (ownLaw j).2]
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg a) j)
      (integral_nonneg fun k => Nat.cast_nonneg (k.choose j)))
  have hOneA (n : ℕ) : (1 + a)^n = z^n := by
    have h : 1 + a = z := by dsimp [a]; ring
    rw [h]
  have hsLaw := (eq10FixedLaw_binomial_pgf ρ a (fun j => (ownLaw j).1) sa).tsum_eq
  simp_rw [hOneA] at hsLaw
  have hsum :
      (∑' j : ℕ, a^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j) =
        ∫ n : ℕ, z^n ∂ρ := by
    calc
      _ = ∑' j : ℕ, a^j * (∫ k : ℕ, (k.choose j : ℝ) ∂ρ) :=
        tsum_congr (fun j => congrArg (a^j * ·) (ownLaw j).2.symm)
      _ = _ := hsLaw
  have prod := (eq10Angular_factorial_series_spectral_product F b
    (volume.restrict (R • A)) x eig a).2
  change HasProd (fun i => 1 + a * x i)
    (∑' j : ℕ, a^j * coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) j) at prod
  rw [hsum] at prod
  have hFactor : (fun i => 1 + a * x i) = (fun i => (1 - x i) + z * x i) := by
    funext i
    dsimp [a]
    ring
  rw [hFactor] at prod
  exact prod

end C181Broader
