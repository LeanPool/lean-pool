/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.QuotientSiteTransversality
public import LeanPool.C179Clock.C179Fold.Model

/-! # Original Four Chart

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.OriginalFourChart
open Set Filter Topology Matrix Polynomial MeasureTheory MeasureTheory.Measure
  MeasuredLiftHyperbolicArea QuotientPortPairDescent QuotientSiteTransversality
  QuadraticClockSameMeasurement FiveTermClock A62U5.Deck
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal
attribute [local instance] upperBorel C179Analytic.QuotientPortPairDescent.surfaceBorel
private local instance : BorelSpace ℍ := ⟨borel_comap.symm⟩
private local instance (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (HostSurface Γ) := ⟨rfl⟩

private def E : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![z.1.re,z.1.im,z.2.re,z.2.im]
  invFun z := (⟨z 0,z 1⟩,⟨z 2,z 3⟩)
  left_inv z := by rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv t := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' a u := by
    ext i
    fin_cases i <;> first | exact Complex.smul_re a _ | exact Complex.smul_im a _

private def rawArea : Measure ℍ := volume.comap UpperHalfPlane.coe
private theorem embedH : MeasurableEmbedding UpperHalfPlane.coe :=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
private local instance : SFinite rawArea := by
  have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
    .comap' _ UpperHalfPlane.continuous_coe embedH
  have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
  change SFinite (volume.comap UpperHalfPlane.coe)
  infer_instance
private local instance : SFinite portArea := by
  change SFinite (rawArea.withDensity _)
  infer_instance

private theorem raw_ac : rawArea ≪ portArea := by
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable
    fun_prop
  · exact ae_of_all _ fun z => by
      change (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞) ≠ 0
      have h : (NNReal.mk z.im z.im_pos.le) ≠ 0 := by
        intro he
        exact z.im_ne_zero (congrArg (fun r : ℝ≥0 => (r:ℝ)) he)
      exact ENNReal.coe_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero h))

private def lifts (x : Chart) : ℍ × ℍ := (leftPort x,rightPort x)
private def up : ℍ × ℍ → ℂ × ℂ := Prod.map UpperHalfPlane.coe UpperHalfPlane.coe
private theorem embedUp : MeasurableEmbedding up := embedH.prodMap embedH
private def complexPair (x : Chart) := E.toContinuousLinearEquiv.symm (x.val)
private theorem complexPair_lifts (x : Chart) : complexPair x=up (lifts x) := rfl
private theorem complexPair_null (ν : Measure Chart) (hν : ν ≪ chartLeb) :
    QuasiMeasurePreserving complexPair ν ((volume : Measure ℂ).prod volume) := by
  have ho : IsOpen chartSet :=
    (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).inter
      (isOpen_lt continuous_const (continuous_apply (3 : Fin 4)))
  have em := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hv : QuasiMeasurePreserving ((↑) : Chart → Fin 4 → ℝ) ν volume := by
    refine ⟨em.measurable.aemeasurable,(hν.map em.measurable).trans ?_⟩
    change ((volume.comap ((↑) : Chart → Fin 4 → ℝ)).map _ ) ≪ volume
    rw [em.map_comap]
    exact Measure.restrict_le_self.absolutelyContinuous
  let L := E.toContinuousLinearEquiv.symm
  have hL : QuasiMeasurePreserving L (volume : Measure (Fin 4 → ℝ)) ((volume : Measure ℂ).prod
    volume) :=
    ⟨L.continuous.measurable.aemeasurable,absolutelyContinuous_isAddHaarMeasure _ _⟩
  exact hL.comp hv

private theorem lifts_meas : Measurable lifts := by
  apply embedUp.measurable_comp_iff.mp
  exact E.toContinuousLinearEquiv.symm.continuous.measurable.comp measurable_subtype_coe

private theorem to_native_pair (ν : Measure Chart) (hν : ν ≪ chartLeb) :
    ν.map lifts ≪ portArea.prod portArea := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hn
  have h0 : (rawArea.prod rawArea) S=0 := (raw_ac.prod raw_ac) hn
  let V := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let R := range UpperHalfPlane.coe
  have he : (rawArea.prod rawArea).map up=V.restrict (R ×ˢ R) := by
    rw [up,← map_prod_map rawArea rawArea embedH.measurable embedH.measurable]
    change ((volume.comap UpperHalfPlane.coe).map UpperHalfPlane.coe).prod
      ((volume.comap UpperHalfPlane.coe).map UpperHalfPlane.coe)=_
    rw [embedH.map_comap,Measure.prod_restrict]
  have hI : V (up '' S)=0 := by
    have hsub : up '' S ⊆ R ×ˢ R := by
      rintro _ ⟨p,_,rfl⟩
      exact ⟨⟨p.1,rfl⟩,⟨p.2,rfl⟩⟩
    have heval : ((rawArea.prod rawArea).map up) (up '' S)=0 := by
      rw [embedUp.map_apply,embedUp.injective.preimage_image]
      exact h0
    rw [he, Measure.restrict_apply (embedUp.measurableSet_image.mpr hS),
      inter_eq_left.mpr hsub] at heval
    exact heval
  have hc := complexPair_null ν hν
  have hpre := preimage_null_of_map_null hc.aemeasurable (hc.absolutelyContinuous hI)
  rw [Measure.map_apply lifts_meas hS]
  apply measure_mono_null _ hpre
  intro x hx
  exact ⟨lifts x,hx,(complexPair_lifts x).symm⟩

/-- Every historical four-coordinate quotient chart law dominated by its
native chartLeb, hence every weighted/restricted chartArea from the
original window theorem, is dominated by the independently constructed
product of actual quotient port areas. No chart selector, area formula
assumption or arbitrary smooth identification is used. -/
theorem historical_chart_quotient_domination (Γ : Subgroup PGL(2, ℝ))
    (ν : Measure Chart) (hν : ν ≪ chartLeb) :
    ν.map (quotientPorts Γ) ≪
      (restrictedPortArea Γ univ).prod (restrictedPortArea Γ univ) := by
  have hc : Continuous (project Γ) := continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)
  have hcm := hc.measurable.prodMap hc.measurable
  have h := (to_native_pair ν hν).map hcm
  unfold restrictedPortArea
  rw [Measure.restrict_univ,map_prod_map _ _ hc.measurable hc.measurable]
  rw [Measure.map_map hcm lifts_meas] at h
  exact h

theorem printed_chart_all_same_marks (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (s : Set Chart) :
    ∀ᵐ z ∂(((chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val
      3)^2)⁻¹))).map (quotientPorts Γ)), ∀ (u w : ℍ),
      Quotient.mk _ u=z.1 → Quotient.mk _ w=z.2 → ∀ (k : Fin 13 → Γ) (y : Fin 13 → ℝ) (τ : ℝ) (P Q
        : ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ r, 0≤r → 0<Q.derivative.eval r) →
        (∀ i, 0≤y i) → StrictMono y → (∀ i, P.eval (dist u (k i • w))=Q.eval (y i)) →
        (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) →
        let p := fun i => (k i)⁻¹ • u
        (∀ i, w.re ≠ (p i).re) ∧ (∀ i j, w.re ≠ ((p i).re+(p j).re)/2) ∧
          Function.Injective p ∧ OriginalGerms (fun i => (k i).val) u w y P Q := by
  have ha := historical_chart_quotient_domination Γ
    ((chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val 3)^2)⁻¹)))
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
  exact ha.ae_le (quotient_original_fit_and_site_separations Γ univ univ)

end C179Analytic.OriginalFourChart
