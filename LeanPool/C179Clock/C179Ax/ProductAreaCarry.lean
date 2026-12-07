/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.ChartClockCut
import Mathlib.Tactic.FinCases

/-! # Product Area Carry

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.ProductAreaCarry
open MeasureTheory MeasureTheory.Measure Set Matrix A62U5.Deck C179Ax.ChartClockCut
  C179Analytic.MeasuredLiftHyperbolicArea C179Analytic.QuotientPortPairDescent
open scoped UpperHalfPlane MatrixGroups ENNReal
attribute [local instance] upperBorel C179Analytic.QuotientPortPairDescent.surfaceBorel
private local instance : BorelSpace ℍ := ⟨borel_comap.symm⟩
private local instance (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (HostSurface Γ) := ⟨rfl⟩
private local instance : SFinite portArea := by
  have em := UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
  have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
    .comap' _ UpperHalfPlane.continuous_coe em
  have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
  unfold portArea; infer_instance

private def enc (p : ℍ × ℍ) : Chart := ⟨liftCoord p,p.1.im_pos,p.2.im_pos⟩
private theorem encMeas : Measurable enc := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact UpperHalfPlane.continuous_re.comp continuous_fst
  · exact UpperHalfPlane.continuous_im.comp continuous_fst
  · exact UpperHalfPlane.continuous_re.comp continuous_snd
  · exact UpperHalfPlane.continuous_im.comp continuous_snd

private theorem encoded_pair : (portArea.prod portArea).map enc ≪ chartLeb := by
  let e : Chart→Fin 4→ℝ := Subtype.val
  have op : IsOpen chartSet := (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt continuous_const (continuous_apply 3))
  have em : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe op.measurableSet
  apply Measure.AbsolutelyContinuous.mk
  intro S hS zero
  have z : volume (e '' S)=0 := by
    rw [←Measure.comap_apply e em.injective (fun _ hs=>em.measurableSet_image.mpr hs) volume hS]
    exact zero
  have h := native_hyperbolic_pair_lift_quasi (volume : Measure (Fin 4→ℝ))
  have raw := preimage_null_of_map_null h.aemeasurable (h.absolutelyContinuous z)
  rw [Measure.map_apply encMeas hS]
  have incl : enc ⁻¹' S ⊆ liftCoord ⁻¹' (e '' S) := fun p hp => ⟨enc p,hp,rfl⟩
  exact measure_mono_null incl raw

private theorem positive_chart : chartLeb ≪ chartArea univ := by
  unfold chartArea
  rw [Measure.restrict_univ]
  apply withDensity_absolutelyContinuous'
  · have coord (i:Fin 4) : Measurable (fun x:Chart => x.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    exact (ENNReal.measurable_ofReal.comp (((coord 1).mul (coord 3)).pow_const
      (2:ℕ)).inv).aemeasurable
  · exact ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (pow_pos (mul_pos x.property.1 x.property.2) 2))).ne'

/-- Reverse carry from the manuscript's product hyperbolic area into the
full printed four-coordinate law. This direction, unlike chart-to-product
domination, actually transports chart-a.e. clock identification to the
product Riemannian area and any separate choice of lift regions, including a
fundamental region. No null-transfer premise, selector or area formula is assumed. -/
theorem product_to_full_chart (Γ : Subgroup PGL(2, ℝ)) (A B : Set ℍ) :
    (restrictedPortArea Γ A).prod (restrictedPortArea Γ B) ≪ (chartArea univ).map (quotientPorts Γ)
      := by
  have hc : Continuous (project Γ) := continuous_quotient_mk' (s:=MulAction.orbitRel Γ ℍ)
  have co (i:Fin 4) : Continuous (fun x:Chart=>((x.val i:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have left : Continuous leftPort := by
    apply Continuous.upperHalfPlaneMk; simp only [Complex.mk_eq_add_mul_I]
    exact (co 0).add ((co 1).mul continuous_const)
  have right : Continuous rightPort := by
    apply Continuous.upperHalfPlaneMk; simp only [Complex.mk_eq_add_mul_I]
    exact (co 2).add ((co 3).mul continuous_const)
  have qm : Measurable (quotientPorts Γ) :=
    (hc.comp left).measurable.prodMk (hc.comp right).measurable
  have h := (encoded_pair.trans positive_chart).map qm
  rw [Measure.map_map qm encMeas] at h
  have incl : (portArea.restrict A).prod (portArea.restrict B) ≪ portArea.prod portArea :=
    (absolutelyContinuous_restrict (s:=A) (μ:=portArea)).prod
      (absolutelyContinuous_restrict (s:=B) (μ:=portArea))
  unfold restrictedPortArea
  rw [map_prod_map _ _ hc.measurable hc.measurable]
  exact (incl.map (hc.measurable.prodMap hc.measurable)).trans h

end C179Ax.ProductAreaCarry
