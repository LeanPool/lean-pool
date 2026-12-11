/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalHardPressure
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeSpatialHilbertBasis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Eq14 Native Physical Spatial Spectrum At Radius -/

public section
noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- In the actual radius-R physical aperture, transport the original band
hard spectrum to the native spatial side. No eigenbasis or trace is supplied;
the extension only adds zero modes, preserving both the true trace and the
original exponential defect floor without a change of constants. -/
theorem eq14_native_physical_spatial_spectrum_at_radius {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let β := volume.real A * volume.real F / (2 * Real.pi)^d
    ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ),
      (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
      (∀ i, 0 ≤ ell i ∧ Real.exp (-(eq10EscapeRate M L) * R) ≤ 1 - ell i) ∧
      Summable ell ∧ (∑' i, ell i) ≤ β * R^d := by
  intro G β
  obtain ⟨I, b, x, he, hg, hs, ht, -, -, -⟩ :=
    eq10Synthesis_dilated_spectrum_hard hd hM hL hR hF hH hP hA
  obtain ⟨K, u, e, -, heU⟩ :=
    PhysicalKernelDeterminant.eq14_spatial_hilbertBasis_of_band G b x he (fun i => (hg i).1)
  let ell : K → ℝ := Function.extend (fun i => e i) (fun i => x i.val) 0
  let δ := Real.exp (-(eq10EscapeRate M L) * R)
  have hC : 0 ≤ eq10EscapeRate M L := by
    unfold eq10EscapeRate
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    positivity
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (zero_le_one.trans hR))
  have hOn (i : {i : I // x i ≠ 0}) : ell (e i) = x i.val := e.injective.extend_apply _ _ i
  have hOff (k : K) (hk : ¬ ∃ i, e i = k) : ell k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hSup : support x ⊆ {i : I | x i ≠ 0} := fun _ h => h
  have hSub := (hasSum_subtype_iff_of_support_subset hSup).2 hs.hasSum
  have hSum : HasSum ell (∑' i, x i) := (hasSum_extend_zero e.injective).2 hSub
  refine ⟨K, u, ell, heU, fun k => ?_, hSum.summable, hSum.tsum_eq.trans_le ht⟩
  change 0 ≤ ell k ∧ δ ≤ 1 - ell k
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [hOn i]
    exact hg i.val
  · rw [hOff k hk, sub_zero]
    exact ⟨le_rfl, hδ1⟩

end C181Broader
