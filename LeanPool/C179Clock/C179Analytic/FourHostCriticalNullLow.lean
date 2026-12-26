/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.FourHostOriginalFitSections
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Four Host Critical Null Low

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.FourHostCriticalNullLow
open Set MeasureTheory MeasureTheory.Measure RecurrenceCountableAtlas FourHostOriginalFitSections

private theorem critical_null_padded {m : ℕ} (hm : m ≤ 4) {W : Set (Coord m)}
    {F : Coord m → Coord 4} (hF : AnalyticOnNhd ℝ F W)
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    μ (F '' {u ∈ W | ¬ Function.Surjective (fderiv ℝ F u)}) = 0 := by
  let R : Coord 4 →L[ℝ] Coord m :=
    ContinuousLinearMap.pi (fun i : Fin m => ContinuousLinearMap.proj (R := ℝ) (Fin.castLE hm i))
  have hs : Function.Surjective R := (Fin.castLE_injective hm).surjective_comp_right
  let C := {u ∈ W | ¬ Function.Surjective (fderiv ℝ F u)}
  let C' := R ⁻¹' C
  let D (z : Coord 4) := (fderiv ℝ F (R z)).comp R
  have hder (z : Coord 4) (hz : z ∈ C') : HasFDerivWithinAt (F ∘ R) (D z) C' z :=
    (((hF (R z) hz.1).differentiableAt.hasFDerivAt).comp z R.hasFDerivAt).hasFDerivWithinAt
  have hzdet (z : Coord 4) (hz : z ∈ C') : (D z).det = 0 := by
    by_contra h
    have hinv : IsUnit (D z).toLinearMap.det := isUnit_iff_ne_zero.mpr h
    let e := LinearMap.equivOfIsUnitDet hinv
    apply hz.2
    intro y
    obtain ⟨v,hv⟩ := e.surjective y
    exact ⟨R v, (LinearMap.equivOfIsUnitDet_apply hinv v).symm.trans hv⟩
  have hn := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hder hzdet
  refine measure_mono_null ?_ hn
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv⟩ := hs u
  refine ⟨v,?_,?_⟩
  · change R v ∈ C
    exact hv.symm ▸ hu
  · exact congrArg F hv

/-- Remove the dimension-at-most-four critical charts from the explicit
four-host obstruction at the cost of a genuine measurable Haar-null set.
The higher-dimensional critical values remain explicit, not declared null. -/
theorem original_fit_section_modulo_high_dimensional_critical_values {U : Set (Coord 8)}
    (hU : IsOpen U) (Y : Fin 13 → Coord 8 → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U)
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    ∃ A : Set (Set (Coord 8)), A.Countable ∧ ⋃₀ A = fits U Y ∧
      ∃ (m : A → ℕ) (W : (i : A) → Set (Coord (m i))) (φ : (i : A) → Coord (m i) → Coord 8),
        (∀ i, m i ≤ 8 ∧ IsOpen (W i) ∧ AnalyticOnNhd ℝ (φ i) (W i) ∧ φ i '' W i = i.val) ∧
        ∃ N : Set (Coord 4), MeasurableSet N ∧ μ N = 0 ∧
          (∀ i, m i ≤ 4 →
            (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i) z)} ⊆ N) ∧
          ∀ x ∈ fits U Y, host x ∉ N →
            (∃ i : A, 4 < m i ∧ host x ∈
              (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i) z)}) ∨
            ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host x ∈ B ∧
              AnalyticOnNhd ℝ σ B ∧ σ (host x) = x ∧ ∀ s ∈ B, σ s ∈ fits U Y ∧ host (σ s) = s := by
  classical
  obtain ⟨A,hAc,hunion,m,W,φ,hcharts,hfit⟩ := four_host_section_through_every_original_fit hU Y hY
  let : Countable A := hAc.to_subtype
  let C (i : A) := (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i) z)}
  let Low := {i : A // m i ≤ 4}
  have hμ (i : Low) : μ (C i.val) = 0 := by
    apply critical_null_padded i.property
    intro z hz
    have hH : AnalyticAt ℝ host (φ i.val z) := by
      apply analyticAt_pi_iff.mpr
      intro j
      exact (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 4 j) : Coord 8 →L[ℝ] ℝ).analyticAt (φ
        i.val z)
    exact hH.comp ((hcharts i.val).2.2.1 z hz)
  obtain ⟨N,hNsub,hNm,hNz⟩ := exists_measurable_superset_of_null (measure_iUnion_null hμ)
  have hlow (i : A) (hi : m i ≤ 4) : C i ⊆ N := (subset_iUnion (fun j : Low => C j.val)
    ⟨i,hi⟩).trans hNsub
  refine ⟨A,hAc,hunion,m,W,φ,hcharts,N,hNm,hNz,hlow,?_⟩
  intro x hx hn
  rcases hfit x hx with hc | hs
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    by_cases hm : m i ≤ 4
    · exact (hn (hlow i hm hi)).elim
    · exact Or.inl ⟨i,lt_of_not_ge hm,hi⟩
  · exact Or.inr hs

end C179Analytic.FourHostCriticalNullLow
