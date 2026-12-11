/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OriginEdgeL1
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv

import LeanPool.LPPCommonDirection.Busemann.Probability.CocycleNaturalMean
import Mathlib.Tactic.Ring

/-!
# Means of signed lattice cocycle increments

Stationarity and the two integrable origin edges determine the mean of every signed lattice
increment. Additivity and translation invariance extend the two edge means to every pair.
-/

public section

open MeasureTheory LPPDifferentiability

namespace LPP.Busemann

/-- Integrability and the signed lattice mean formula follow from the two
integrable origin edges by additivity and translation invariance. -/
theorem cocycle_lattice_pair_integrable_mean
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C : Lattice → Lattice → Environment → ℝ)
    (hC : isShiftCovariantCocycle (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) C)
    (hL1 : hasIntegrableOriginEdges (environmentLaw μ) C)
    (x y : Lattice) :
    Integrable (C x y) (environmentLaw μ) ∧
    (∫ ω : Environment, C x y ω ∂environmentLaw μ) =
      ((y.1 - x.1 : ℤ) : ℝ) *
        (∫ ω : Environment, C 0 ((1 : ℤ), (0 : ℤ)) ω ∂environmentLaw μ) +
      ((y.2 - x.2 : ℤ) : ℝ) *
        (∫ ω : Environment, C 0 ((0 : ℤ), (1 : ℤ)) ω ∂environmentLaw μ) := by
  let mean₁ : ℝ := ∫ ω : Environment, C 0 ((1 : ℤ), (0 : ℤ)) ω ∂environmentLaw μ
  let mean₂ : ℝ := ∫ ω : Environment, C 0 ((0 : ℤ), (1 : ℤ)) ω ∂environmentLaw μ
  have forward_mean (u v : Lattice) (hu₁ : u.1 ≤ v.1) (hu₂ : u.2 ≤ v.2) :
      Integrable (C u v) (environmentLaw μ) ∧
      (∫ ω : Environment, C u v ω ∂environmentLaw μ) =
        ((v.1 - u.1 : ℤ) : ℝ) * mean₁ + ((v.2 - u.2 : ℤ) : ℝ) * mean₂ := by
    let d : ℕ × ℕ := ((v.1 - u.1).toNat, (v.2 - u.2).toNat)
    have hd₁ : (d.1 : ℤ) = v.1 - u.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hu₁)
    have hd₂ : (d.2 : ℤ) = v.2 - u.2 := Int.toNat_of_nonneg (sub_nonneg.mpr hu₂)
    have hsite : ((d.1 : ℤ), (d.2 : ℤ)) + u = v := by
      apply Prod.ext
      · change (d.1 : ℤ) + u.1 = v.1
        rw [hd₁, sub_add_cancel]
      · change (d.2 : ℤ) + u.2 = v.2
        rw [hd₂, sub_add_cancel]
    have hcov : C u v =ᵐ[environmentLaw μ]
        (C 0 ((d.1 : ℤ), (d.2 : ℤ)) ∘ environmentTranslationEquiv u) := by
      filter_upwards [hC.2.1 0 ((d.1 : ℤ), (d.2 : ℤ)) u] with ω hω
      simpa only [zero_add, hsite, Function.comp_apply] using hω
    have hshift := measurePreserving_environmentTranslationEquiv μ u
    have horigin := integrable_cocycle_nat_displacement μ C hC hL1 d
    have hcomp := hshift.integrable_comp_of_integrable horigin
    refine ⟨hcomp.congr hcov.symm, ?_⟩
    have hcast₁ : (d.1 : ℝ) = ((v.1 - u.1 : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) hd₁
    have hcast₂ : (d.2 : ℝ) = ((v.2 - u.2 : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) hd₂
    calc
      (∫ ω : Environment, C u v ω ∂environmentLaw μ) =
          ∫ ω : Environment, C 0 ((d.1 : ℤ), (d.2 : ℤ)) (environmentTranslationEquiv u ω)
            ∂environmentLaw μ := integral_congr_ae hcov
      _ = ∫ ω : Environment, C 0 ((d.1 : ℤ), (d.2 : ℤ)) ω ∂environmentLaw μ :=
        hshift.integral_comp' (C 0 ((d.1 : ℤ), (d.2 : ℤ)))
      _ = (d.1 : ℝ) * mean₁ + (d.2 : ℝ) * mean₂ :=
        integral_cocycle_nat_displacement μ C hC hL1 d
      _ = ((v.1 - u.1 : ℤ) : ℝ) * mean₁ + ((v.2 - u.2 : ℤ) : ℝ) * mean₂ := by
        rw [hcast₁, hcast₂]
  let z : Lattice := (max x.1 y.1, max x.2 y.2)
  have hxz := forward_mean x z (le_max_left x.1 y.1) (le_max_left x.2 y.2)
  have hyz := forward_mean y z (le_max_right x.1 y.1) (le_max_right x.2 y.2)
  have hdiff : C x y =ᵐ[environmentLaw μ] (fun ω => C x z ω - C y z ω) := by
    filter_upwards [hC.2.2] with ω hω
    have hadd : C x y ω + C y z ω = C x z ω := hω x y z
    rw [← hadd, add_sub_cancel_right]
  refine ⟨(hxz.1.sub hyz.1).congr hdiff.symm, ?_⟩
  change (∫ ω : Environment, C x y ω ∂environmentLaw μ) =
    ((y.1 - x.1 : ℤ) : ℝ) * mean₁ + ((y.2 - x.2 : ℤ) : ℝ) * mean₂
  calc
    (∫ ω : Environment, C x y ω ∂environmentLaw μ) =
        ∫ ω : Environment, C x z ω - C y z ω ∂environmentLaw μ := integral_congr_ae hdiff
    _ = (∫ ω : Environment, C x z ω ∂environmentLaw μ) -
          (∫ ω : Environment, C y z ω ∂environmentLaw μ) := integral_sub hxz.1 hyz.1
    _ = ((y.1 - x.1 : ℤ) : ℝ) * mean₁ + ((y.2 - x.2 : ℤ) : ℝ) * mean₂ := by
      rw [hxz.2, hyz.2]
      simp only [Int.cast_sub]
      ring

end LPP.Busemann
