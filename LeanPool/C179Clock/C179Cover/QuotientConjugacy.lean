/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
import Mathlib.Algebra.Group.End
import Mathlib.Topology.Homeomorph.Defs

/-! The literal quotient map of a deck conjugacy preserves global orbit distances. -/

@[expose] public section

namespace C179Cover

open A62U5.Deck Metric
open scoped MatrixGroups UpperHalfPlane

noncomputable section

theorem c179_E3_actual_conj_smul (A g : PGL(2, ℝ)) (x : ℍ) :
    (A * g * A⁻¹) • (A • x) = A • (g • x) := by
  rw [mul_smul, mul_smul, inv_smul_smul]

/-- The ambient real projective action preserves all hyperbolic distances. -/
theorem c179_E3_original_ambient_action_isometry (A : PGL(2, ℝ)) : Isometry (fun x : ℍ => A • x) :=
  Isometry.of_dist_eq fun x y => subgroup_dist (⊤ : Subgroup PGL(2, ℝ)) ⟨A, Subgroup.mem_top A⟩ x y

/-- The descended map of an exact deck-group conjugacy is a homeomorphism and preserves
the global nearest-orbit distance on every pair of quotient points. -/
theorem quotient_conjugacy_isometry (Γ Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] [ProperlyDiscontinuousSMul Λ ℍ]
    (A : PGL(2, ℝ)) (hEq : Λ.map (MulAut.conj A).toMonoidHom = Γ)
    (F : HostSurface Λ → HostSurface Γ) (hF : IsOpenQuotientMap F)
    (hLift : ∀ x : ℍ, F (Quotient.mk _ x) = Quotient.mk _ (A • x)) :
    ∃ e : HostSurface Λ ≃ₜ HostSurface Γ, (∀ x, e x = F x) ∧
      ∀ x y, orbitDistance Γ (e x) (e y) = orbitDistance Λ x y := by
  have injectiveF : Function.Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x₀ y₀ hxy
    rw [hLift, hLift] at hxy
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.eq''.mp hxy))
    have hK : (k : PGL(2, ℝ)) ∈ Λ.map (MulAut.conj A).toMonoidHom := hEq.symm ▸ k.property
    obtain ⟨g, hg, hgk⟩ := Subgroup.mem_map.mp hK
    apply Quotient.eq''.mpr
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨⟨g, hg⟩, ?_⟩
    have hImage : A • (g • y₀) = A • x₀ := by
      rw [← c179_E3_actual_conj_smul A g y₀]
      change A * g * A⁻¹ = (k : PGL(2, ℝ)) at hgk
      rw [hgk]
      exact hk
    exact (c179_E3_original_ambient_action_isometry A).injective hImage
  let e := (Equiv.ofBijective F ⟨injectiveF, hF.surjective⟩).toHomeomorphOfContinuousOpen
    hF.continuous hF.isOpenMap
  refine ⟨e, fun _ => rfl, ?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro x₀ y₀
  change orbitDistance Γ (F (Quotient.mk _ x₀)) (F (Quotient.mk _ y₀)) =
    orbitDistance Λ (Quotient.mk _ x₀) (Quotient.mk _ y₀)
  rw [hLift, hLift]
  change infDist (A • x₀) (MulAction.orbit Γ (A • y₀)) = infDist x₀ (MulAction.orbit Λ y₀)
  have imageDistance (g : PGL(2, ℝ)) :
      dist (A • x₀) ((A * g * A⁻¹) • (A • y₀)) = dist x₀ (g • y₀) := by
    rw [c179_E3_actual_conj_smul A g y₀]
    exact (c179_E3_original_ambient_action_isometry A).dist_eq x₀ (g • y₀)
  obtain ⟨g, hg⟩ := nearest_orbit Λ x₀ y₀
  obtain ⟨k, hk⟩ := nearest_orbit Γ (A • x₀) (A • y₀)
  apply le_antisymm
  · rw [hg]
    change infDist (A • x₀) (MulAction.orbit Γ (A • y₀)) ≤ dist x₀ ((g : PGL(2, ℝ)) • y₀)
    rw [← imageDistance (g : PGL(2, ℝ))]
    apply infDist_le_dist_of_mem
    have hImage := Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom g.property
    exact MulAction.mem_orbit_iff.mpr ⟨⟨_, hEq ▸ hImage⟩, rfl⟩
  · rw [hk]
    have hK : (k : PGL(2, ℝ)) ∈ Λ.map (MulAut.conj A).toMonoidHom := hEq.symm ▸ k.property
    obtain ⟨l, hl, hlk⟩ := Subgroup.mem_map.mp hK
    change A * l * A⁻¹ = (k : PGL(2, ℝ)) at hlk
    change infDist x₀ (MulAction.orbit Λ y₀) ≤ dist (A • x₀) ((k : PGL(2, ℝ)) • (A • y₀))
    rw [← hlk, imageDistance l]
    exact infDist_le_dist_of_mem (MulAction.mem_orbit_iff.mpr ⟨⟨l, hl⟩, rfl⟩)

end
end C179Cover
