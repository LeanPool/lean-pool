/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeHostFundamentalDomain
public import LeanPool.C179Clock.C179Cover.ActualE3UpstairsPortAreaInvariance
public import LeanPool.C179Clock.C179Cover.ActualPrintedProp8IntervalCover

/-! Appendix E: Actual E3 Canonical Quotient Area. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck MeasureTheory Set
open C179Analytic.MeasuredLiftHyperbolicArea C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups UpperHalfPlane MeasureTheory ENNReal NNReal
attribute [local instance] upperBorel surfaceBorel
noncomputable section

private theorem c179_E3_area_project_measurable (Γ : Subgroup PGL(2, ℝ)) :
    Measurable (project Γ) := by
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (HostSurface Γ) := ⟨rfl⟩
  exact continuous_quotient_mk'.measurable

/-- Independence is explicitly on the original Borel quotient. Apply the stock
fundamental-domain theorem upstairs, rather than changing the quotient measure
instance in the claim. -/
theorem c179_E3_original_borel_fundamental_push_independent
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (D E : Set ℍ)
    (hD : IsFundamentalDomain Γ D portArea) (hE : IsFundamentalDomain Γ E portArea) :
    restrictedPortArea Γ D = restrictedPortArea Γ E := by
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : Countable Γ := actual_deck_countable Γ
  let : SMulInvariantMeasure Γ ℍ portArea := c179_E3_actual_deck_portArea_invariant Γ
  have hp : Measurable (project Γ) := c179_E3_area_project_measurable Γ
  ext W hW
  simp only [restrictedPortArea,Measure.map_apply hp hW,Measure.restrict_apply (hW.preimage hp)]
  apply hD.measure_set_eq hE (hW.preimage hp)
  intro g
  ext x
  change project Γ (g • x) ∈ W ↔ project Γ x ∈ W
  rw [show project Γ (g • x) = project Γ x from c179_E3_original_orbit_point_smul Γ g x]

/-- The quotient measure formed by one representative of each genuine orbit,
shown below to have the exact original hyperbolic chart restriction. -/
def c179E3OriginalHostArea (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [IsMulTorsionFree Γ] : Measure (HostSurface Γ) :=
  restrictedPortArea Γ (Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ))

theorem c179_E3_original_host_area_any_fundamental
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (D : Set ℍ) (hD : IsFundamentalDomain Γ D portArea) :
    c179E3OriginalHostArea Γ = restrictedPortArea Γ D := by
  let F := Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ)
  have hF : IsFundamentalDomain Γ F portArea :=
    (Classical.choose_spec (c179_E3_original_native_borel_fundamental_domain Γ)).2.2
  exact c179_E3_original_borel_fundamental_push_independent Γ F D hF hD

private theorem c179_E3_fundamental_from_actual_borel_section
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (D : Set ℍ) (hD : MeasurableSet D) (hInj : Set.InjOn (project Γ) D)
    (hSurj : Set.SurjOn (project Γ) D Set.univ) :
    IsFundamentalDomain Γ D portArea := by
  apply IsFundamentalDomain.mk' hD.nullMeasurableSet
  intro x
  obtain ⟨y,hy,hxy⟩ := hSurj (Set.mem_univ (project Γ x))
  obtain ⟨g,hg⟩ := (c179_E3_original_orbit_point_eq Γ y x).mp hxy
  have hG : g • x ∈ D := hg.symm ▸ hy
  refine ⟨g,hG,?_⟩
  intro g' hg'
  have hPts : g' • x = g • x := hInj hg' hG
    ((c179_E3_original_orbit_point_smul Γ g' x).trans
      (c179_E3_original_orbit_point_smul Γ g x).symm)
  have hOne : g⁻¹*g' = 1 := by
    apply c179_E3_original_host_stabilizer_trivial Γ x
    rw [mul_smul,hPts,inv_smul_smul]
  calc
    g' = g*(g⁻¹*g') := by rw [mul_inv_cancel_left]
    _ = g := by rw [hOne,mul_one]

/-- The literal Riemannian area readback on any original injective local lift
chart, exhibited by replacing representatives over that same chart only. -/
theorem c179_E3_original_host_area_injective_chart
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (U : Set ℍ) (hU : IsOpen U) (hInj : Set.InjOn (project Γ) U) :
    (c179E3OriginalHostArea Γ).restrict (project Γ '' U) = restrictedPortArea Γ U := by
  classical
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (HostSurface Γ) := ⟨rfl⟩
  let p := project Γ
  let W : Set (HostSurface Γ) := p '' U
  have hp : Measurable p := c179_E3_area_project_measurable Γ
  have hQ : IsOpenQuotientMap p := MulAction.isOpenQuotientMap_quotientMk
  have hW : MeasurableSet W := (hQ.isOpenMap _ hU).measurableSet
  let D := Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ)
  have hD : MeasurableSet D ∧ Set.BijOn p D Set.univ ∧ IsFundamentalDomain Γ D portArea :=
    Classical.choose_spec (c179_E3_original_native_borel_fundamental_domain Γ)
  let E := (D \ p ⁻¹' W) ∪ U
  have hE : MeasurableSet E := (hD.1.diff (hW.preimage hp)).union hU.measurableSet
  have hEInj : Set.InjOn p E := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hD.2.1.injOn hx.1 hy.1 hxy
    · have hyW : p y ∈ W := ⟨y,hy,rfl⟩
      exact (hx.2 (show p x ∈ W from hxy.symm ▸ hyW)).elim
    · have hxW : p x ∈ W := ⟨x,hx,rfl⟩
      exact (hy.2 (show p y ∈ W from hxy ▸ hxW)).elim
    · exact hInj hx hy hxy
  have hESurj : Set.SurjOn p E Set.univ := by
    intro y hy
    by_cases h : y ∈ W
    · obtain ⟨x,hx,hxy⟩ := h
      exact ⟨x,Or.inr hx,hxy⟩
    · obtain ⟨x,hx,hxy⟩ := hD.2.1.surjOn hy
      exact ⟨x,Or.inl ⟨hx,fun hxW => h (hxy ▸ hxW)⟩,hxy⟩
  have hEfund := c179_E3_fundamental_from_actual_borel_section Γ E hE hEInj hESurj
  rw [c179_E3_original_host_area_any_fundamental Γ E hEfund]
  ext S hS
  rw [Measure.restrict_apply hS]
  change ((portArea.restrict E).map p) (S ∩ W) = ((portArea.restrict U).map p) S
  rw [Measure.map_apply hp (hS.inter hW),Measure.map_apply hp hS,
    Measure.restrict_apply ((hS.inter hW).preimage hp),Measure.restrict_apply (hS.preimage hp)]
  have hSet : p ⁻¹' (S ∩ W) ∩ E = p ⁻¹' S ∩ U := by
    ext x
    constructor
    · intro hx
      rcases hx.2 with hD' | hU'
      · exact (hD'.2 hx.1.2).elim
      · exact ⟨hx.1.1,hU'⟩
    · intro hx
      exact ⟨⟨hx.1,⟨x,hx.2,rfl⟩⟩,Or.inr hx.2⟩
  rw [hSet]

/-- The original hyperbolic quotient area has finite total mass on a compact host.
The quotient charts have the same measure as their bounded upstairs lift balls. -/
theorem c179_E3_original_host_area_finite (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ] [CompactSpace (HostSurface Γ)] :
    IsFiniteMeasure (c179E3OriginalHostArea Γ) := by
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : BorelSpace ℍ := ⟨borel_comap.symm⟩
  let : BorelSpace (HostSurface Γ) := ⟨rfl⟩
  let : IsLocallyFiniteMeasure portArea := by
    have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
      .comap' _ UpperHalfPlane.continuous_coe
        UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
    have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
    let y (z : ℍ) : ℝ≥0 := ⟨z.im, z.im_pos.le⟩
    have hy : Continuous y := by
      have hEq : y = fun z : ℍ => Real.toNNReal z.im := by
        funext z
        apply NNReal.eq
        exact (Real.coe_toNNReal z.im z.im_pos.le).symm
      rw [hEq]
      exact continuous_real_toNNReal.comp UpperHalfPlane.continuous_im
    have hy0 (z : ℍ) : y z ≠ 0 := by
      intro h
      exact z.im_pos.ne' (congrArg (fun a : ℝ≥0 => (a : ℝ)) h)
    exact IsLocallyFiniteMeasure.withDensity_coe ((continuous_const.div hy hy0).pow 2)
  obtain ⟨z, r, hInj, hCover⟩ := c179_E3_original_host_countable_lift_balls Γ
  let μ := c179E3OriginalHostArea Γ
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro q
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hCover.symm ▸ Set.mem_univ q)
    let U := Metric.ball (z n) (r n)
    have hOpen : IsOpen (project Γ '' U) :=
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ Metric.isOpen_ball
    refine ⟨project Γ '' U, hOpen.mem_nhds hn, ?_⟩
    change c179E3OriginalHostArea Γ (project Γ '' U) < ∞
    calc
      c179E3OriginalHostArea Γ (project Γ '' U) =
          ((c179E3OriginalHostArea Γ).restrict (project Γ '' U)) Set.univ := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ = portArea U := by
        rw [c179_E3_original_host_area_injective_chart Γ U Metric.isOpen_ball (hInj n).2,
          restrictedPortArea, Measure.map_apply (c179_E3_area_project_measurable Γ)
          MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter]
      _ < ∞ := (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (z n) (r n)).measure_lt_top
  exact ⟨isCompact_univ.measure_lt_top⟩

/-- Conull Prop.8 implication for the product of the actual original geometric
quotient areas, now with the exact native chart-local area identity. -/
theorem c179_E3_original_prop8_canonical_host_area
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ] :
    ∀ᵐ z ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
      ∀ u v : ℍ, project Γ u = z.1 → project Γ v = z.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
        (u' v' : ℍ) (D : ℝ), DiamLe Λ D → 0 < D →
        ((nativeCalibratedArrivals Λ u' v' ∩ Icc 0 (171*D) ⊆ nativeCalibratedArrivals Γ u v) ∨
         ∃ a : ℝ, 0 ≤ a ∧
           nativeCalibratedArrivals Λ u' v' ∩ Icc a (a+344*D) ⊆ nativeCalibratedArrivals Γ u v) →
        c179NativeProp8Cover Γ Λ u v u' v' := by
  let F := Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ)
  exact c179_E3_original_prop8_restricted_product_area Γ F F

end
end C179Cover
