/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalL2Unitary
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialAction

/-! Identify the actual spatial restriction on the full band space with one classical band-feature
synthesis, by a unitary change of coefficient domain. The only unitary used is the constructed
classical Fourier one, not a hypothesized transform. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform ENNReal Pointwise
namespace C181Broader
namespace UnitaryWindow
variable {d : ℕ}
local notation "V" => PhysicalSpace d
local notation "H2" => Lp ℂ 2 (volume : Measure V)
local notation "U" => ClassicalSynthesis.unitary V
private def cut (Q : Set V) := LpToLpRestrictCLM V ℂ ℂ volume 2 Q

/-- The L² subspace whose transformed coefficient vanishes outside the cycle band. -/
def band (F : Set V) : Submodule ℂ H2 :=
  ((cut (eq10CycleBand F)ᶜ).comp (U).toLinearIsometry.toContinuousLinearMap).ker

instance (F : Set V) : CompleteSpace (band F) :=
  ((cut (eq10CycleBand F)ᶜ).comp
    (U).toLinearIsometry.toContinuousLinearMap).isClosed_ker.completeSpace_coe

private theorem mem_band (F : Set V) (hF : MeasurableSet F) (v : H2) :
    v ∈ band F ↔ ∀ᵐ p ∂volume, p ∉ eq10CycleBand F → U v p = 0 := by
  let O := (eq10CycleBand F)ᶜ
  have hm : MeasurableSet O := (eq10CycleBand_measurable_native hF).compl
  let u := U v
  change cut O u = 0 ↔ ∀ᵐ p ∂volume, p ∈ O → u p = 0
  rw [← ae_restrict_iff' hm]
  have he := LpToLpRestrictCLM_coeFn ℂ O u
  have hz := Lp.coeFn_zero ℂ 2 (volume.restrict O)
  exact ⟨fun h => he.symm.trans ((Lp.ext_iff.mp h).trans hz),
    fun h => Lp.ext (he.trans (Filter.EventuallyEq.trans h hz.symm))⟩

private def coeffMap (F : Set V) : band F →L[ℂ] Lp ℂ 2 (volume.restrict (eq10CycleBand F)) :=
  ((cut (eq10CycleBand F)).comp (U).toLinearIsometry.toContinuousLinearMap).comp (band F).subtypeL

private theorem coeff_norm {F : Set V} (hF : MeasurableSet F) (v : band F) :
    ‖coeffMap F v‖ = ‖v‖ := by
  let Q := eq10CycleBand F
  let f := U v.val
  have hm : MeasurableSet Q := eq10CycleBand_measurable_native hF
  have hz := (mem_band F hF v.val).mp v.property
  have hq : Q.indicator (⇑f) =ᵐ[volume] f := by
    filter_upwards [hz] with p hp
    by_cases h : p ∈ Q
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hp h]
  have hc := LpToLpRestrictCLM_coeFn ℂ Q f
  calc
    ‖coeffMap F v‖ = (eLpNorm (⇑f) 2 (volume.restrict Q)).toReal := by
      change ‖cut Q f‖ = _
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (p:=2) hc)
    _ = (eLpNorm (Q.indicator (⇑f)) 2 volume).toReal :=
      congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet).symm
    _ = ‖f‖ := by rw [eLpNorm_congr_ae hq, Lp.norm_def]
    _ = _ := (U).norm_map v.val

private theorem coeff_surj {F : Set V} (hF : MeasurableSet F) :
    Function.Surjective (coeffMap F) := by
  intro w
  let Q := eq10CycleBand F
  have hm : MeasurableSet Q := eq10CycleBand_measurable_native hF
  let q := Q.indicator (⇑w)
  have qm : MemLp q 2 volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Lp.memLp
    w)
  let f := qm.toLp q
  have fq : ⇑f =ᵐ[volume] q := qm.coeFn_toLp
  have hz : ∀ᵐ p ∂volume, p ∉ Q → f p = 0 := by
    filter_upwards [fq] with p hp hQ
    exact hp.trans (indicator_of_notMem hQ _)
  have hmem : (U).symm f ∈ band F := by
    apply (mem_band F hF _).mpr
    rw [(U).apply_symm_apply]
    exact hz
  refine ⟨⟨(U).symm f, hmem⟩, ?_⟩
  change cut Q (U ((U).symm f)) = w
  rw [(U).apply_symm_apply]
  apply Lp.ext
  apply (LpToLpRestrictCLM_coeFn ℂ Q f).trans
  filter_upwards [ae_restrict_of_ae fq, ae_restrict_mem hm] with p hp hs
  exact hp.trans (indicator_of_mem hs _)

/-- Identify a band-limited signal isometrically with its coefficient on the occupied band. -/
def coefficients {F : Set V} (hF : MeasurableSet F) :
    band F ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (eq10CycleBand F)) :=
  LinearIsometryEquiv.ofSurjective
    {toLinearMap := (coeffMap F).toLinearMap, norm_map' := coeff_norm hF} (coeff_surj hF)

/-- Restrict a band-limited signal to the chosen spatial aperture. -/
def inside (F A : Set V) : band F →L[ℂ] Lp ℂ 2 (volume.restrict A) :=
  (cut A).comp (band F).subtypeL

theorem aperture_eq {F : Set V} (hF : MeasurableSet F) (A : Set V)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)] :
    inside F A = ((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict A)).comp (coefficients hF).toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  let f := U v.val
  have hz := (mem_band F hF v.val).mp v.property
  have inv := (ClassicalSynthesis.unitary_reads_both V f (eq10Supported_integrable hF f hz)).2
  change ⇑((U).symm (U v.val)) =ᵐ[volume] _ at inv
  rw [(U).symm_apply_apply] at inv
  have rhs := eq10Supported_inverse_readback hF A f hz
  have pre : ⇑v.val =ᵐ[volume.restrict A] (𝓕⁻ (⇑f) : V → ℂ) := ae_restrict_of_ae inv
  apply Lp.ext
  change ⇑(cut A v.val) =ᵐ[volume.restrict A] ⇑(((eq10PhysicalSynthesis d).operator
    (volume.restrict (eq10CycleBand F)) (volume.restrict A)) (cut (eq10CycleBand F) f))
  exact (LpToLpRestrictCLM_coeFn ℂ A v.val).trans (pre.trans rhs.symm)

/-- The Fourier coefficient isometry preserves the aperture discount. -/
theorem true_discount_eq {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet F)
    (A : Set (PhysicalSpace d)) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict A)] (z : ℝ) :
    eq10SpatialDiscount (inside F A) z = eq10SpatialDiscount
      ((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict
        A)) z := by
  rw [aperture_eq hF A]
  exact eq10SpatialDiscount_comp_isometry _ _ _

end UnitaryWindow
end C181Broader
