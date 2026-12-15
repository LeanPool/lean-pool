/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeRelativeCover
public import LeanPool.C179Clock.C179Cover.ActualGuestRealComparison
public import LeanPool.C179Clock.C179Cover.ActualIntervalWordPatch
public import LeanPool.C179Clock.C179Cover.ConullHostScalar

/-! Appendix E: Actual Printed Prop8 Interval Cover. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Metric MeasureTheory A62U5.Deck C179Cover.CalibratedAcquisition
open C179Analytic.MeasuredLiftHyperbolicArea C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups UpperHalfPlane MeasureTheory
attribute [local instance] upperBorel surfaceBorel
noncomputable section

/-- The literal original cover conclusion. Everything refers to the original
orbit surfaces and their original nearest-orbit distances. -/
def c179NativeProp8Cover
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v' : ℍ) : Prop :=
    ∃ A : PGL(2, ℝ), ∃ hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ,
      let F := c179E3NativeQuotientMap Γ Λ A hInc
      IsCoveringMap F ∧ Function.Surjective F ∧ (∀ q : HostSurface Γ, Finite (F ⁻¹' {q})) ∧
      (∀ p : HostSurface Λ, ∃ W : Set (HostSurface Λ), p ∈ W ∧ IsOpen W ∧
        ∀ x ∈ W, ∀ y ∈ W, orbitDistance Γ (F x) (F y) = orbitDistance Λ x y) ∧
      ((F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ u ∧
        F (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ v) ∨
       (F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ v ∧
        F (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ u))

private theorem c179_E3_original_quotient_local_distance
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Λ ℍ] (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    let F := c179E3NativeQuotientMap Γ Λ A hInc
    ∀ p : HostSurface Λ, ∃ W : Set (HostSurface Λ), p ∈ W ∧ IsOpen W ∧
      ∀ x ∈ W, ∀ y ∈ W, orbitDistance Γ (F x) (F y) = orbitDistance Λ x y := by
  let : ContinuousConstSMul Λ ℍ := surfaceCont Λ
  have hQ : IsOpenQuotientMap (c179E3NativeOrbitPoint Λ) := MulAction.isOpenQuotientMap_quotientMk
  intro F p
  obtain ⟨z,rfl⟩ := hQ.surjective p
  obtain ⟨r,hr,hDistance⟩ := c179_E3_native_quotient_map_small_ball_distance Γ Λ A hInc z
  refine ⟨c179E3NativeOrbitPoint Λ '' ball z r,⟨z,mem_ball_self hr,rfl⟩,
    hQ.isOpenMap _ isOpen_ball,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h := hDistance x hx y hy
  exact h.1.trans h.2.symm

/-- Both exact printed comparison windows imply the same original finite
locally isometric covering and the unordered original port conclusion. -/
theorem c179_E3_original_prop8_both_intervals
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Λ ℍ] (u v u' v' : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 < D)
    (hInj : Function.Injective (actualHostScalar Γ u v))
    (hBand :
      (nativeCalibratedArrivals Λ u' v' ∩ Icc 0 (171 * D) ⊆ nativeCalibratedArrivals Γ u v) ∨
      ∃ a : ℝ, 0 ≤ a ∧
        nativeCalibratedArrivals Λ u' v' ∩ Icc a (a + 344 * D) ⊆ nativeCalibratedArrivals Γ u v) :
    c179NativeProp8Cover Γ Λ u v u' v' := by
  obtain ⟨s,t,hPatch⟩ :=
    original_intervals_supply_actual_translated_word_patch Γ Λ u v u' v' hD h0 hBand
  let v₀ : ℍ := s • v'
  obtain ⟨_,T,_,hScalar,hMatch⟩ :=
    original_guest_real_linear_comparison Γ Λ u v u' v₀ hD h0.le t hInj hPatch
  obtain ⟨A,hInc,hOpen,hPorts⟩ :=
    c179_E3_original_native_quotient_unordered_ports Γ Λ u v u' v₀ hD h0.le t T hScalar hMatch
  have hCover := c179_E3_original_native_cover_finite_fibers Γ Λ hD v₀ A hInc
  refine ⟨A,hInc,hCover.1,hOpen.surjective,hCover.2,
    c179_E3_original_quotient_local_distance Γ Λ A hInc,?_⟩
  let F := c179E3NativeQuotientMap Γ Λ A hInc
  have hs : c179E3NativeOrbitPoint Λ v₀ = c179E3NativeOrbitPoint Λ v' :=
    c179_E3_original_orbit_point_smul Λ s v'
  change ((F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ u ∧
        F (c179E3NativeOrbitPoint Λ v₀) = c179E3NativeOrbitPoint Γ v) ∨
       (F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ v ∧
        F (c179E3NativeOrbitPoint Λ v₀) = c179E3NativeOrbitPoint Γ u)) at hPorts
  rw [hs] at hPorts
  exact hPorts

/-- The exact checked restricted original product area, with the conull
selection made *before* original lifts, guest, diameter and interval choices. -/
theorem c179_E3_original_prop8_restricted_product_area
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (U V : Set ℍ) :
    ∀ᵐ z ∂((restrictedPortArea Γ U).prod (restrictedPortArea Γ V)),
      ∀ u v : ℍ, project Γ u = z.1 → project Γ v = z.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
        (u' v' : ℍ) (D : ℝ), DiamLe Λ D → 0 < D →
        ((nativeCalibratedArrivals Λ u' v' ∩ Icc 0 (171*D) ⊆ nativeCalibratedArrivals Γ u v) ∨
         ∃ a : ℝ, 0 ≤ a ∧
           nativeCalibratedArrivals Λ u' v' ∩ Icc a (a+344*D) ⊆ nativeCalibratedArrivals Γ u v) →
        c179NativeProp8Cover Γ Λ u v u' v' := by
  filter_upwards [original_cover_conull_host_scalar_all_lifts Γ U V] with z hz
  intro u v hu hv Λ hAct u' v' D hD h0 hBand
  exact c179_E3_original_prop8_both_intervals Γ Λ u v u' v' hD h0 (hz u v hu hv) hBand

end
end C179Cover
