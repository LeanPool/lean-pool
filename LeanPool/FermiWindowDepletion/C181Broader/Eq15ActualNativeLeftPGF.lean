/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeSpatialSoftProduct
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualExponentialDepthCount
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16OriginalCountPGFNativeSpectrum
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14OriginalPhysicalSpatialTrace
import Mathlib.Tactic.Linarith

/-! # Eq15 Actual Native Left PGF -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace C181Broader

/-- Quantitative strict gaps in the original spatial spectrum, on any
native left eigenbasis. This uses the actual same-G physical escape bound. -/
theorem eq15_actual_native_left_gap {d : ℕ} {I : Type*} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hF : MeasurableSet F) {M L R : ℝ}
    (hH : MeasurableSet (R • A)) (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ)
    (he : let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
            (volume.restrict (R • A))
          ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    ∀ i, Real.exp (-eq10EscapeRate M L * R) ≤ 1-ell i := by
  intro i
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict (R • A))
  let w := G.adjoint (u i)
  have hEn : ‖w‖^2 = ell i := by
    have h := G.adjoint.apply_norm_sq_eq_inner_adjoint_right (u i)
    rw [adjoint_adjoint] at h
    change ‖w‖^2 = (inner ℂ (u i) (G w)).re at h
    rw [he i, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.norm_eq_one] at h
    simpa using h
  have hn : 0 ≤ ell i := hEn ▸ sq_nonneg ‖w‖
  by_cases hZero : ell i = 0
  · rw [hZero, sub_zero]
    apply Real.exp_le_one_iff.mpr
    have hC : 0 ≤ eq10EscapeRate M L := by
      unfold eq10EscapeRate
      have hLog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      have hMP : 0 ≤ M := zero_le_one.trans hM
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (zero_le_one.trans hR)
  have hp : 0 < ell i := lt_of_le_of_ne hn (Ne.symm hZero)
  have hLeft : ‖G w‖^2 = (ell i)^2 := by
    change ‖G (G.adjoint (u i))‖^2 = _
    rw [he
      i, norm_smul, u.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hn]
  have hBox (x : PhysicalSpace d) (hx : x ∈ R • A) : ‖x‖ ≤ L * R := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mul_comm L R]
    exact mul_le_mul_of_nonneg_left (hA y hy) (zero_le_one.trans hR)
  have h := eq10Synthesis_exponential_defect hd hM hL hR hF hH hP hBox w
  change Real.exp (-eq10EscapeRate M L * R)*‖w‖^2 ≤ ‖w‖^2 - ‖G w‖^2 at h
  rw [hEn, hLeft] at h
  have hFinal : Real.exp (-eq10EscapeRate M L * R) * ell i ≤ (1-ell i) * ell i := by
    nlinarith only [h]
  exact (mul_le_mul_iff_left₀ hp).1 hFinal

/-- The same observed count's polynomial generating function in the
very left spectral basis that defines h_R. The archived native right-basis
law is used only to identify the canonical series; left and right index
sets are never presumed equal. -/
theorem eq15_actual_observed_left_pgf {d : ℕ} {I : Type} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hS : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ)
    (he : let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
            (volume.restrict (R • A))
          ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Integrable (fun n : ℕ => z^n) ρ ∧
      HasProd (fun i => 1-ell i + z * ell i) (∫ n : ℕ, z^n ∂ρ) := by
  classical
  intro ρ z hz hz₁
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict (R • A))
  let Z := eq10AngularSeries F (R • A) z
  have hRp : 0 ≤ R := zero_le_one.trans hR
  have em := (eq10Angular_series_saturation hd hM hL hR hF.measurableSet (hA.smul R).measurableSet
    hP hAb).1 z ⟨hz, hz₁⟩
  obtain ⟨hZ, hAct⟩ : 0 < Z ∧ IsPhysicalWindowAction G z (-Real.log Z) := em
  have h0 := eq14_actual_spatial_eigen_unit_interval F (R • A) hF.measurableSet
    (hA.smul R).measurableSet u ell he
  have hg := eq15_actual_native_left_gap hd A F hF.measurableSet (hA.smul R).measurableSet
    hM hL hR hP hAb u ell he
  have hsum := (eq14_actual_real_radius_spatial_trace F A hRp u ell he).1
  have hLeft := (eq15_native_soft_product_of_action G u ell he hz hz₁ hZ
    (Real.exp_pos _) (fun i => (h0 i).1) hg hsum hAct).2.2
  obtain ⟨J, v, k, hk, _, _, hBase⟩ := eq16_original_count_pgf_native_spectrum A F hA hF hRp P S
    hS law
  obtain ⟨hInt, hPr⟩ := hBase z hz hz₁
  have hRef := (eq10Angular_factorial_series_spectral_product F v (volume.restrict (R • A))
    k hk (z-1)).2
  have hRef' : HasProd (fun i : J => 1-k i + z * k i) Z :=
    hRef.congr (fun i ↦ by ring_nf)
  exact ⟨hInt, (hRef'.unique hPr) ▸ hLeft⟩

end C181Broader
