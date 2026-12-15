/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.PrintedStatement
public import LeanPool.C179Clock.C179Cover.ActualE3CanonicalQuotientArea
public import LeanPool.C179Clock.C179Cover.ActualE3NativePresentedConverse
public import LeanPool.C179Clock.C179Cover.ActualTwoSidedPointedIsometry
public import LeanPool.C179Clock.C179Cover.ClockCalibration

/-! The exact clock theorem and Appendix E with a common original port area. -/

@[expose] public section

namespace C179Cover

open A62U5.Deck C179Ax.UnmarkedTrain MeasureTheory Polynomial Set
open C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups MeasureTheory UpperHalfPlane

attribute [local instance] surfaceBorel

noncomputable section

/-- The original geometric product area selects the host ports before the guest in the
calibrated two-sided result. The reverse direction uses the same generic host pair. -/
theorem actual_canonical_area_two_sided_isometry (Γ : Subgroup PGL(2, ℝ))
    [IsMulTorsionFree Γ] [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)] :
    ∀ᵐ q ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
      ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
        [CompactSpace (HostSurface Λ)] (u' v' : ℍ) (D : ℝ),
        DiamLe Γ D → DiamLe Λ D → 0 < D → ∀ I : Set ℝ, GeometryWindow D I →
        nativeCalibratedArrivals Γ u v ∩ I = nativeCalibratedArrivals Λ u' v' ∩ I →
        NativePointedIsometry Γ Λ u v u' v' := by
  let F := Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ)
  let μ := (c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)
  let : IsFiniteMeasure (c179E3OriginalHostArea Γ) := c179_E3_original_host_area_finite Γ
  let : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hGeneric : ∀ᵐ q ∂μ, ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
      Function.Injective (actualHostScalar Γ u v) :=
    original_cover_conull_host_scalar_all_lifts Γ F F
  obtain ⟨s, hsAE, hsMeas, hs⟩ := hGeneric.exists_measurable_mem
  have hsMass : μ s = μ Set.univ := measure_congr (Filter.eventuallyEqSet_univ.mpr hsAE)
  filter_upwards [(ae_mem_iff_measure_eq hsMeas.nullMeasurableSet).mpr hsMass] with q hq
  intro u v hu hv Λ _ _ _ u' v' D hΓ hΛ hD I hI hEqual
  exact actual_two_sided_pointed_isometry Γ Λ u v u' v' hΓ hΛ hD (hs q hq u v hu hv) hI hEqual

/-- The bounded clock experiment calibrates the separate geometry experiment for one
common conull set of host ports. One-sided containment gives a pointed cover and complete
equality with both diameter bounds gives a pointed isometry. -/
theorem actual_clock_then_pointed_geometry (Γ : Subgroup PGL(2, ℝ))
    [IsMulTorsionFree Γ] [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)] :
    ∀ᵐ q ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
      ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
        [CompactSpace (HostSurface Λ)] (u' v' : ℍ) (D t : ℝ),
        DiamLe Λ D → 0 < D → 0 ≤ t → ∀ o : Bool, (o = true → PositiveHost Λ) →
        ∀ P Q : ℝ[X], P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
          (∀ x, 0 ≤ x → 0 < P.derivative.eval x) → (∀ x, 0 ≤ x → 0 < Q.derivative.eval x) →
          Q.eval '' (marks Λ u' v' ∩ Icc t (t + (if o then 26 * D else 50 * D))) ⊆
            P.eval '' marks Γ u v →
          EqOn P.eval Q.eval (Ici 0) ∧
          (∀ I : Set ℝ, GeometryWindow D I →
            Q.eval '' (marks Λ u' v' ∩ I) ⊆ P.eval '' marks Γ u v →
            c179NativeProp8Cover Γ Λ u v u' v') ∧
          (DiamLe Γ D → ∀ I : Set ℝ, GeometryWindow D I →
            P.eval '' (marks Γ u v ∩ I) = Q.eval '' (marks Λ u' v' ∩ I) →
            NativePointedIsometry Γ Λ u v u' v') := by
  let F := Classical.choose (c179_E3_original_native_borel_fundamental_domain Γ)
  change ∀ᵐ q ∂((restrictedPortArea Γ F).prod (restrictedPortArea Γ F)), _
  filter_upwards [C179Winding.PrintedStatement.manuscript_headline Γ F F,
    original_cover_conull_host_scalar_all_lifts Γ F F] with q hSync hGeneric
  intro u v hu hv Λ _ _ _ u' v' D t hΛ hD ht o hOrient P Q hP hQ dP dQ hClockFit
  have hClocks := hSync u v hu hv Λ D t hΛ hD.le ht o hOrient u' v' P Q hP hQ dP dQ hClockFit
  have hInj := hGeneric u v hu hv
  refine ⟨hClocks, ?_, ?_⟩
  · intro I hI hRecorded
    have hCalibrated := calibrated_containment_of_clock_agreement Γ Λ u v u' v' P Q I
      dP hClocks hRecorded
    exact c179_E3_original_prop8_both_intervals Γ Λ u v u' v' hΛ hD hInj
      (GeometryWindow.intervals_of_subset Γ Λ u v u' v' hI hCalibrated)
  · intro hΓ I hI hRecorded
    exact actual_two_sided_pointed_isometry Γ Λ u v u' v' hΓ hΛ hD hInj hI
      (calibrated_equality_of_clock_agreement Γ Λ u v u' v' P Q I dP dQ hClocks hRecorded)

end
end C179Cover
