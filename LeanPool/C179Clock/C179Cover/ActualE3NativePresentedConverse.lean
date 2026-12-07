/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeQuotientPortMap
public import LeanPool.C179Clock.C179Cover.ActualIntervalWordPatch

/-! Appendix E: Actual E3 Native Presented Converse. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- One actual C179 E.3 endpoint-matching transport gives all original guest
calibrated arrivals in the original host, not merely either finite window. -/
theorem c179_E3_native_presented_cover_arrival_converse
    (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v' : ℍ) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ)
    (hPorts :
      let F := c179E3NativeQuotientMap Γ Λ A hInc
      ((F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ u ∧
        F (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ v) ∨
       (F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ v ∧
        F (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ u))) :
    nativeCalibratedArrivals Λ u' v' ⊆ nativeCalibratedArrivals Γ u v := by
  rintro _ ⟨g,rfl⟩
  have hk : A*(g:PGL(2, ℝ))*A⁻¹ ∈ Γ :=
    hInc (Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom g.property)
  let k : Γ := ⟨A*(g:PGL(2, ℝ))*A⁻¹,hk⟩
  have hIso := c179_E3_original_ambient_action_isometry A
  have hTransport : k • (A • v') = A • (g • v') :=
    c179_E3_actual_conj_smul A (g:PGL(2, ℝ)) v'
  have hDist : dist (A • u') (k • (A • v')) = dist u' (g • v') := by
    rw [hTransport]
    exact hIso.dist_eq u' (g • v')
  rcases hPorts with h | h
  · obtain ⟨a,ha⟩ := (c179_E3_original_orbit_point_eq Γ (A • u') u).mp h.1
    obtain ⟨b,hb⟩ := (c179_E3_original_orbit_point_eq Γ (A • v') v).mp h.2
    refine ⟨a⁻¹*k*b,?_⟩
    calc
      dist u ((a⁻¹*k*b) • v) =
          dist (a • u) (a • ((a⁻¹*k*b) • v)) :=
        (subgroup_dist Γ a u ((a⁻¹*k*b) • v)).symm
      _ = dist (a • u) (k • (b • v)) := by
        simp only [mul_smul,smul_inv_smul]
      _ = _ := by rw [ha,hb,hDist]
  · obtain ⟨a,ha⟩ := (c179_E3_original_orbit_point_eq Γ (A • u') v).mp h.1
    obtain ⟨b,hb⟩ := (c179_E3_original_orbit_point_eq Γ (A • v') u).mp h.2
    refine ⟨b⁻¹*k⁻¹*a,?_⟩
    calc
      dist u ((b⁻¹*k⁻¹*a) • v) =
          dist ((k*b) • u) ((k*b) • ((b⁻¹*k⁻¹*a) • v)) :=
        (subgroup_dist Γ (k*b) u ((b⁻¹*k⁻¹*a) • v)).symm
      _ = dist (k • (b • u)) (a • v) := by
        simp only [mul_smul,smul_inv_smul]
      _ = dist (a • v) (k • (b • u)) := dist_comm _ _
      _ = _ := by rw [ha,hb,hDist]

end
end C179Cover
