/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeQuotientPortMap
public import LeanPool.C179Clock.C179Cover.ActualGuestRealComparison
public import LeanPool.C179Clock.C179Cover.ActualIntervalWordPatch
public import LeanPool.C179Clock.C179Cover.HostDeckScalar
public import LeanPool.C179Clock.C179Cover.QuotientConjugacy
public import LeanPool.C179Clock.C179Cover.ReversePatch

/-! The common calibrated interval upgrades the native Appendix E cover to an isometry. -/

@[expose] public section

namespace C179Cover

open A62U5.Deck CalibratedAcquisition Set Metric
open C179Analytic.QuotientPortPairDescent (project)
open C179Ax.UnmarkedTrain (marks)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-- A global isometry of the original orbit surfaces preserving the unordered ports. -/
def NativePointedIsometry (Γ Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v' : ℍ) : Prop :=
  ∃ F : HostSurface Λ ≃ₜ HostSurface Γ,
    (∀ x y, orbitDistance Γ (F x) (F y) = orbitDistance Λ x y) ∧
    ((F (project Λ u') = project Γ u ∧
      F (project Λ v') = project Γ v) ∨
     (F (project Λ u') = project Γ v ∧
      F (project Λ v') = project Γ u))

/-- Complete calibrated equality on one eligible interval forces the original pointed isometry. -/
theorem actual_two_sided_pointed_isometry (Γ Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v' : ℍ) {D : ℝ} (hΓ : DiamLe Γ D) (hΛ : DiamLe Λ D) (hD : 0 < D)
    (hInjective : Function.Injective (actualHostScalar Γ u v)) {I : Set ℝ} (hI : GeometryWindow D I)
    (hEqual : marks Γ u v ∩ I = marks Λ u' v' ∩ I) :
    NativePointedIsometry Γ Λ u v u' v' := by
  have forward : marks Λ u' v' ∩ I ⊆ marks Γ u v := hEqual ▸ inter_subset_left
  have backward : marks Γ u v ∩ I ⊆ marks Λ u' v' := hEqual.symm ▸ inter_subset_left
  obtain ⟨s, t, hPatch⟩ := original_intervals_supply_actual_translated_word_patch Γ Λ u v u' v'
    hΛ hD hI forward
  obtain ⟨sHost, tHost, hHostPatch⟩ := original_intervals_supply_actual_translated_word_patch
    Λ Γ u' v' u v hΓ hD hI backward
  let v₀ : ℍ := s • v'
  let z : ℍ := t • v₀
  obtain ⟨_, T, _, hScalar, hMatch⟩ :=
    original_guest_real_linear_comparison Γ Λ u v u' v₀ hΛ hD.le t hInjective hPatch
  obtain ⟨A, _, C, _, hInc, hBranches⟩ :=
    c179_E3_original_native_host_subgroup_and_ports Γ Λ u v u' v₀ hΛ hD.le t T hScalar hMatch
  let H := Λ.map (MulAut.conj A).toMonoidHom
  have hGuestLabels (g : Λ) : ∃ k : PGL(2, ℝ), k ∈ H ∧
      T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (k * (C : PGL(2, ℝ))) := by
    rcases hBranches with h | h
    · exact ⟨_, Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom g.property, h.2.2.2 _⟩
    · exact ⟨_, Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom (Λ.inv_mem g.property),
        h.2.2.2 _⟩
  let b : Γ := tHost * sHost
  have hLabels (g : Γ) (hg : g ∈ wordBall (alphabet Γ (sHost • v) D) 85) :
      ∃ k : PGL(2, ℝ), k ∈ H ∧ ((g * b : Γ) : PGL(2, ℝ)) = k * (C : PGL(2, ℝ)) := by
    obtain ⟨l, hl⟩ := hHostPatch g hg
    let l₀ : Λ := l * (t * s)⁻¹
    have hLift : l₀ • z = l • v' := by
      change (l * (t * s)⁻¹) • (t • (s • v')) = l • v'
      rw [← mul_smul t s, ← mul_smul]
      simp [mul_assoc]
    have hDist : dist u ((g * b) • v) = dist u' (l₀ • z) := by
      rw [hLift]
      simpa only [b, ← mul_smul, mul_assoc] using hl
    obtain ⟨k, hk, hT⟩ := hGuestLabels l₀
    let m : Γ := ⟨k * (C : PGL(2, ℝ)), Γ.mul_mem (hInc hk) C.property⟩
    have hScalarEqual : coverScalar u v (actualDeckMatrix ((g * b : Γ) : PGL(2, ℝ))) =
        coverScalar u v (actualDeckMatrix (m : PGL(2, ℝ))) := by
      calc
        _ = coverScalar u' z (actualDeckMatrix (l₀ : PGL(2, ℝ))) := by
          rw [actual_deck_calibrated_scalar, actual_deck_calibrated_scalar]
          exact congrArg Real.cosh hDist
        _ = _ := by
          rw [← hScalar, hT]
    have hm := actual_host_deck_scalar_injective Γ u v hInjective hScalarEqual
    exact ⟨k, hk, congrArg Subtype.val hm⟩
  have hEq : Λ.map (MulAut.conj A).toMonoidHom = Γ :=
    subgroup_eq_of_reverse_patch Γ H hΓ hD.le (sHost • v) b C hInc hLabels
  let F := c179E3NativeQuotientMap Γ Λ A hEq.le
  obtain ⟨e, heF, hDistance⟩ := quotient_conjugacy_isometry Γ Λ A hEq F
    (c179_E3_native_quotient_map_open Γ Λ A hEq.le) (fun _ => rfl)
  have he (x : ℍ) : e (project Λ x) = project Γ (A • x) :=
    (heF _).trans (c179_E3_native_quotient_map_mk Γ Λ A hEq.le x)
  have hPortGuest : project Λ z = project Λ v' :=
    (c179_E3_original_orbit_point_smul Λ t v₀).trans (c179_E3_original_orbit_point_smul Λ s v')
  have hPortHost : project Γ ((C : PGL(2, ℝ)) • v) = project Γ v :=
    c179_E3_original_orbit_point_smul Γ C v
  refine ⟨e, hDistance, ?_⟩
  rcases hBranches with h | h
  · exact Or.inl ⟨(he u').trans (congrArg (project Γ) h.1),
      ((congrArg e hPortGuest.symm).trans (he z)).trans
        ((congrArg (project Γ) h.2.2.1).trans hPortHost)⟩
  · exact Or.inr ⟨(he u').trans ((congrArg (project Γ) h.2.2.1).trans hPortHost),
      ((congrArg e hPortGuest.symm).trans (he z)).trans
        (congrArg (project Γ) h.1)⟩

end
end C179Cover
