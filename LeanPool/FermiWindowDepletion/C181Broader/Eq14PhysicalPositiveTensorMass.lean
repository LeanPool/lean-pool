/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ScaledPhysicalSincTail
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PositivePhysicalPeriodLeakage
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Eq14 Physical Positive Tensor Mass -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- Physical coordinate product of an actual scalar wave, always integrated
using the native Euclidean Haar chart. -/
@[expose] def eq14PhysicalPositiveTensor {d : ℕ} (w : ℝ → ℝ)
    (x : PhysicalSpace d) : ℝ := ∏ i, w (x.ofLp i)

private theorem eq14_physical_finite_product_integral {d : ℕ} (w : Fin d → ℝ → ℝ) :
    (∫ x : PhysicalSpace d, ∏ i, w i (x.ofLp i)) = ∏ i, ∫ t : ℝ, w i t := by
  calc
    _ = ∫ x : Fin d → ℝ, ∏ i, w i (x i) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp' (fun p
        : Fin d → ℝ => ∏ i, w i (p i))
    _ = _ := integral_fintype_prod_volume_eq_prod w

/-- The normalized positive scalar wave gives a probability density on the
same d-dimensional physical space, including exact integrability. -/
theorem eq14_physical_positive_tensor_mass {d : ℕ} (w : ℝ → ℝ)
    (hI : Integrable w) (h₀ : ∀ t, 0 ≤ w t) (hMass : (∫ t, w t) = 1) :
    Integrable (eq14PhysicalPositiveTensor (d:=d) w) ∧
      (∀ x, 0 ≤ eq14PhysicalPositiveTensor (d:=d) w x) ∧
      (∫ x, eq14PhysicalPositiveTensor (d:=d) w x) = 1 := by
  have hIt : Integrable (fun x : Fin d → ℝ => ∏ i, w (x i)) volume :=
    Integrable.fintype_prod (fun _ : Fin d => hI)
  refine ⟨(PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable hIt,
    fun x => Finset.prod_nonneg (fun i _ => h₀ (x.ofLp i)), ?_⟩
  change (∫ x : PhysicalSpace d, ∏ i, w (x.ofLp i)) = 1
  rw [eq14_physical_finite_product_integral (fun _ : Fin d => w)]
  simp only [hMass, Finset.prod_const_one]

/-- Exact coordinate marginal event of the actual physical tensor:
one restricted factor, while all the remaining true normalized factors
integrate to one. -/
theorem eq14_physical_positive_tensor_marginal {d : ℕ} (w : ℝ → ℝ) (hMass : (∫ t, w t) = 1)
    (j : Fin d) {D : Set ℝ} (hD : MeasurableSet D) :
    (∫ x in {x : PhysicalSpace d | x.ofLp j ∈ D}, eq14PhysicalPositiveTensor w x) =
      ∫ t in D, w t := by
  classical
  let E : Set (PhysicalSpace d) := {x | x.ofLp j ∈ D}
  let f (i : Fin d) : ℝ → ℝ := if i = j then D.indicator w else w
  have hE : MeasurableSet E := hD.preimage
    ((measurable_pi_apply j).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable)
  change (∫ x in E, eq14PhysicalPositiveTensor w x) = _
  rw [← integral_indicator hE]
  calc
    _ = ∫ x : PhysicalSpace d, ∏ i, f i (x.ofLp i) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases hx : x.ofLp j ∈ D
      · rw [indicator_of_mem (show x ∈ E from hx)]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i
          simp only [f, ite_eq_left rfl, indicator_of_mem hx]
        · simp only [f, ite_eq_right hi]
      · rw [indicator_of_notMem (show x ∉ E from hx)]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [f, ite_eq_left rfl, indicator_of_notMem hx]
    _ = ∏ i, ∫ t, f i t := eq14_physical_finite_product_integral f
    _ = ∏ i : Fin d, if i = j then (∫ t in D, w t) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp only [f, ite_eq_left rfl, integral_indicator hD, ite_true]
      · simp only [f, ite_eq_right hi, hMass]
    _ = _ := Fintype.prod_ite_eq' j (fun _ => ∫ t in D, w t)

end C181Broader
