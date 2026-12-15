/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCenteredForwardLinear
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Eq14 Actual Forward Direct Sum -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped FourierTransform

namespace C181Broader

/-- Whole actual physical trial on finitely many disjoint-cell labels and
the same finite set of retained physical modes. No finite projection is
applied to the wave or to its sum. -/
@[expose] def eq14ActualForwardDirectSum {d : ℕ} (b R h q L : ℝ)
    (J K : Finset (Fin d → ℤ)) : (J → K → ℂ) →ₗ[ℂ] PhysicalL2 d :=
  ∑ i : J, ((eq14ActualCenteredForwardLinear b R h q L i K).comp
    (eq14FiniteForwardCoefficients K)).comp (LinearMap.proj i)

theorem eq14_actual_forward_direct_sum_apply {d : ℕ} (b R h q L : ℝ)
    (J K : Finset (Fin d → ℤ)) (a : J → K → ℂ) :
    eq14ActualForwardDirectSum b R h q L J K a =
      ∑ i : J, eq14ActualCenteredForwardWave b R h q L i K (eq14FiniteForwardCoefficients K (a
        i)) := by
  rw [eq14ActualForwardDirectSum, LinearMap.sum_apply]
  rfl

/-- Exact tensor coefficient dimension. This is an actual rank once the
whole-space Gram and band restriction yield injectivity. -/
theorem eq14_actual_forward_direct_sum_finrank {d : ℕ} (J K : Finset (Fin d → ℤ)) :
    Module.finrank ℂ (J → K → ℂ) = J.card * K.card := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

/-- The unprojected sum of original translated physical trial waves
retains its exact support in the same original F on the native Fourier side. -/
theorem eq14_actual_forward_direct_sum_support {d : ℕ} {b R h q L δ : ℝ}
    (J K : Finset (Fin d → ℤ)) (a : J → K → ℂ)
    (Fminus F : Set (PhysicalSpace d)) (hr : 2 * Real.pi * b ≤ δ)
    (hBand : ∀ j ∈ K, (2 * Real.pi) • forwardCycleMode L⁻¹ j ∈ Fminus)
    (hPad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) :
    ∀ᵐ y ∂volume, y ∉ eq10CycleBand F →
      (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
        (eq14ActualForwardDirectSum b R h q L J K a) y = 0 := by
  let f (i : J) := (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
    (eq14ActualCenteredForwardWave b R h q L i K (eq14FiniteForwardCoefficients K (a i)))
  have hFamily : ∀ i : J, ∀ᵐ p ∂volume, p ∉ eq10CycleBand F → f i p = 0 := by
    intro i
    have hS := eq14_actual_centered_forward_density_support i.val K
      (eq14FiniteForwardCoefficients K (a i)) Fminus F hr hBand hPad (R:=R) (h:=h) (q:=q)
    filter_upwards [eq14_actual_centered_forward_wave_frequency b R h q L i K
      (eq14FiniteForwardCoefficients K (a i))] with p hp hOff
    change f i p = _ at hp
    exact hp.trans (by
      by_contra hn
      exact hOff (hS hn))
  rw [eq14_actual_forward_direct_sum_apply]
  change ∀ᵐ y ∂volume, y ∉ eq10CycleBand F →
    (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
      (∑ i : J, eq14ActualCenteredForwardWave b R h q L i K
        (eq14FiniteForwardCoefficients K (a i))) y = 0
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f,
    (Filter.eventually_all.2 hFamily)] with y hy hy' hOff
  change (∑ i : J, f i) y = 0
  rw [hy]
  exact Finset.sum_eq_zero (fun i _ => hy' i hOff)

end C181Broader
