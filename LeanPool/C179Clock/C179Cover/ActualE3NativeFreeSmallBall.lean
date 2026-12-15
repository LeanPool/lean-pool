/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeQuotientPortMap
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! Appendix E: Actual E3 Native Free Small Ball. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck Metric
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem c179_E3_original_host_stabilizer_trivial
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (z : ℍ) (g : Γ) (hg : g • z = z) : g = 1 := by
  let S := MulAction.stabilizer Γ z
  let : Finite S := ProperlyDiscontinuousSMul.finite_stabilizer z
  let a : S := ⟨g,hg⟩
  have ha : a = 1 := (isOfFinOrder_of_finite a).eq_one'
  exact congrArg (fun b : S => (b : Γ)) ha

/-- Genuine small hyperbolic balls, strictly separated from every nonidentity
translate in the actual host group. -/
theorem c179_E3_original_host_small_ball
    (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (z : ℍ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' ball z r) (ball z r)) ∧
      (∀ x ∈ ball z r, ∀ y ∈ ball z r, ∀ g : Γ, g ≠ 1 → dist x y < dist x (g • y)) := by
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  obtain ⟨U,hU,hSep⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hU
  have hMove (g : Γ) (hg : g ≠ 1) : R ≤ dist z (g • z) := by
    by_contra! hlt
    have hz : z ∈ U := hB (mem_ball_self hR)
    have hgz : g • z ∈ U := hB (by simpa only [mem_ball,dist_comm] using hlt)
    apply hg
    exact c179_E3_original_host_stabilizer_trivial Γ z g
      (hSep g ⟨g • z,⟨z,hz,rfl⟩,hgz⟩)
  have hStrict (x : ℍ) (hx : x ∈ ball z (R/4)) (y : ℍ) (hy : y ∈ ball z (R/4))
      (g : Γ) (hg : g ≠ 1) : dist x y < dist x (g • y) := by
    have hx' : dist x z < R/4 := hx
    have hy' : dist y z < R/4 := hy
    have h₁ := dist_triangle z x (g • z)
    have h₂ := dist_triangle x (g • y) (g • z)
    have h₃ := dist_triangle x z y
    rw [dist_comm z x] at h₁
    rw [subgroup_dist Γ g y z] at h₂
    rw [dist_comm z y] at h₃
    linarith only [hx',hy',h₁,h₂,h₃,hMove g hg]
  refine ⟨R/4, by linarith only [hR],?_,hStrict⟩
  intro g hg
  refine Set.disjoint_left.mpr ?_
  intro w hw hwb
  obtain ⟨y,hy,rfl⟩ := hw
  have hn := hStrict (g • y) hwb y hy g hg
  rw [dist_self] at hn
  exact (not_lt_of_ge dist_nonneg) hn

private theorem c179_E3_orbit_distance_eq_identity (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (x y : ℍ)
    (h : ∀ g : Γ, dist x y ≤ dist x (g • y)) :
    orbitDistance Γ (c179E3NativeOrbitPoint Γ x) (c179E3NativeOrbitPoint Γ y) = dist x y := by
  change infDist x (MulAction.orbit Γ y) = dist x y
  obtain ⟨g,hg⟩ := nearest_orbit Γ x y
  exact le_antisymm (infDist_le_dist_of_mem (MulAction.mem_orbit_self y)) (hg.symm ▸ h g)

/-- The exact covering candidate is locally isometric for the original orbit
distances, both read with the same original source lifts. -/
theorem c179_E3_native_quotient_map_small_ball_distance
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Λ ℍ] (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (z : ℍ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball z r, ∀ y ∈ ball z r,
      let F := c179E3NativeQuotientMap Γ Λ A hInc
      orbitDistance Γ (F (c179E3NativeOrbitPoint Λ x)) (F (c179E3NativeOrbitPoint Λ y)) = dist x y ∧
      orbitDistance Λ (c179E3NativeOrbitPoint Λ x) (c179E3NativeOrbitPoint Λ y) = dist x y := by
  obtain ⟨r,hr,_,hBall⟩ := c179_E3_original_host_small_ball Γ (A • z)
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have hIso := c179_E3_original_ambient_action_isometry A
  have hxA : A • x ∈ ball (A • z) r := by
    change dist (A • x) (A • z) < r
    rw [hIso.dist_eq x z]
    exact hx
  have hyA : A • y ∈ ball (A • z) r := by
    change dist (A • y) (A • z) < r
    rw [hIso.dist_eq y z]
    exact hy
  have hHost (g : Γ) : dist (A • x) (A • y) ≤ dist (A • x) (g • (A • y)) := by
    by_cases hg : g = 1
    · rw [hg,one_smul]
    · exact (hBall (A • x) hxA (A • y) hyA g hg).le
  have hGuest (g : Λ) : dist x y ≤ dist x (g • y) := by
    have hg : A*(g:PGL(2, ℝ))*A⁻¹ ∈ Γ :=
      hInc (Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom g.property)
    have ht := hHost (⟨_,hg⟩ : Γ)
    change dist (A • x) (A • y) ≤ dist (A • x) ((A*(g:PGL(2, ℝ))*A⁻¹) • (A • y)) at ht
    rw [c179_E3_actual_conj_smul A (g:PGL(2, ℝ)) y,
      hIso.dist_eq x y, hIso.dist_eq x ((g : PGL(2, ℝ)) • y)] at ht
    exact ht
  refine ⟨?_,c179_E3_orbit_distance_eq_identity Λ x y hGuest⟩
  rw [c179_E3_native_quotient_map_mk,c179_E3_native_quotient_map_mk,
    c179_E3_orbit_distance_eq_identity Γ (A • x) (A • y) hHost,hIso.dist_eq x y]

end
end C179Cover
