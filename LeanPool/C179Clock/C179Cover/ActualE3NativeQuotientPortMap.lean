/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3OriginalSubgroupInclusion
public import Mathlib.Topology.Algebra.ConstMulAction

/-! Appendix E: Actual E3 Native Quotient Port Map. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The image of an upper-half-plane lift in the original deck quotient. -/
def c179E3NativeOrbitPoint (Γ : Subgroup PGL(2, ℝ)) (x : ℍ) : HostSurface Γ :=
  Quotient.mk (MulAction.orbitRel Γ ℍ) x

theorem c179_E3_original_orbit_point_eq (Γ : Subgroup PGL(2, ℝ)) (x y : ℍ) :
    c179E3NativeOrbitPoint Γ x = c179E3NativeOrbitPoint Γ y ↔ ∃ g : Γ, g • y = x := by
  change Quotient.mk (MulAction.orbitRel Γ ℍ) x = Quotient.mk (MulAction.orbitRel Γ ℍ) y ↔ _
  exact Quotient.eq''.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

theorem c179_E3_original_orbit_point_smul (Γ : Subgroup PGL(2, ℝ)) (g : Γ) (x : ℍ) :
    c179E3NativeOrbitPoint Γ (g • x) = c179E3NativeOrbitPoint Γ x :=
  (c179_E3_original_orbit_point_eq Γ (g • x) x).mpr ⟨g,rfl⟩

theorem c179_E3_actual_conj_smul (A g : PGL(2, ℝ)) (x : ℍ) :
    (A*g*A⁻¹) • (A • x) = A • (g • x) := by
  rw [mul_smul,mul_smul,inv_smul_smul]

/-- Literal map of original physical orbit quotients; no normality required. -/
def c179E3NativeQuotientMap (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) : HostSurface Λ → HostSurface Γ :=
  Quotient.lift (fun x => c179E3NativeOrbitPoint Γ (A • x)) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    have hf : A*(g:PGL(2, ℝ))*A⁻¹ ∈ Γ :=
      hInc (Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom g.property)
    rw [← hg]
    change c179E3NativeOrbitPoint Γ (A • (g : PGL(2, ℝ)) • y) = _
    rw [← c179_E3_actual_conj_smul A (g:PGL(2, ℝ)) y]
    exact c179_E3_original_orbit_point_smul Γ ⟨_,hf⟩ (A • y))

theorem c179_E3_native_quotient_map_mk (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (x : ℍ) :
    c179E3NativeQuotientMap Γ Λ A hInc (c179E3NativeOrbitPoint Λ x) =
      c179E3NativeOrbitPoint Γ (A • x) := rfl

theorem c179_E3_original_ambient_action_isometry (A : PGL(2, ℝ)) :
    Isometry (fun z : ℍ => A • z) :=
  Isometry.of_dist_eq fun x y =>
    subgroup_dist (⊤ : Subgroup PGL(2, ℝ)) ⟨A,Subgroup.mem_top A⟩ x y

theorem c179_E3_native_quotient_map_open (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    IsOpenQuotientMap (c179E3NativeQuotientMap Γ Λ A hInc) := by
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : ContinuousConstSMul Λ ℍ := surfaceCont Λ
  let : ContinuousConstSMul (PGL(2, ℝ)) ℍ :=
    ⟨fun p => (c179_E3_original_ambient_action_isometry p).continuous⟩
  have hΓ : IsOpenQuotientMap (c179E3NativeOrbitPoint Γ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hΛ : IsOpenQuotientMap (c179E3NativeOrbitPoint Λ) :=
    MulAction.isOpenQuotientMap_quotientMk
  let Achart : ℍ ≃ₜ ℍ := Homeomorph.smul A
  have hComp : c179E3NativeQuotientMap Γ Λ A hInc ∘ c179E3NativeOrbitPoint Λ =
      c179E3NativeOrbitPoint Γ ∘ Achart := rfl
  refine ⟨?_,hΛ.isQuotientMap.continuous_iff.mpr ?_,hΛ.isOpenMap_iff.mpr ?_⟩
  · have hs : Function.Surjective
        (c179E3NativeQuotientMap Γ Λ A hInc ∘ c179E3NativeOrbitPoint Λ) := by
      rw [hComp]
      exact hΓ.surjective.comp Achart.surjective
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨c179E3NativeOrbitPoint Λ x,hx⟩
  · rw [hComp]
    exact hΓ.continuous.comp Achart.continuous
  · rw [hComp]
    exact hΓ.isOpenMap.comp Achart.isOpenMap

/-- On the literal original quotients, the same transport matches the unordered
two original ports; the B85 anchor and translated guest lift disappear only
by their own true deck equivalences. -/
theorem c179_E3_original_native_quotient_unordered_ports
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hScalar : ∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' (t • v₀) X)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ A : PGL(2, ℝ), ∃ hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ,
      let F := c179E3NativeQuotientMap Γ Λ A hInc
      IsOpenQuotientMap F ∧
        ((F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ u ∧
          F (c179E3NativeOrbitPoint Λ v₀) = c179E3NativeOrbitPoint Γ v) ∨
         (F (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ v ∧
          F (c179E3NativeOrbitPoint Λ v₀) = c179E3NativeOrbitPoint Γ u)) := by
  obtain ⟨A,_,C,_,hInc,hPort⟩ :=
    c179_E3_original_native_host_subgroup_and_ports Γ Λ u v u' v₀ hΛ h0 t T hScalar hMatch
  let F := c179E3NativeQuotientMap Γ Λ A hInc
  have hF (x : ℍ) : F (c179E3NativeOrbitPoint Λ x) = c179E3NativeOrbitPoint Γ (A • x) := rfl
  have ht : F (c179E3NativeOrbitPoint Λ v₀) = c179E3NativeOrbitPoint Γ (A • (t • v₀)) :=
    (congrArg F (c179_E3_original_orbit_point_smul Λ t v₀).symm).trans (hF (t • v₀))
  have hC : c179E3NativeOrbitPoint Γ ((C:PGL(2, ℝ)) • v) = c179E3NativeOrbitPoint Γ v :=
    c179_E3_original_orbit_point_smul Γ C v
  refine ⟨A,hInc,c179_E3_native_quotient_map_open Γ Λ A hInc,?_⟩
  rcases hPort with h | h
  · exact Or.inl ⟨(hF u').trans (congrArg (c179E3NativeOrbitPoint Γ) h.1),
      (ht.trans (congrArg (c179E3NativeOrbitPoint Γ) h.2.2.1)).trans hC⟩
  · exact Or.inr ⟨((hF u').trans (congrArg (c179E3NativeOrbitPoint Γ) h.2.2.1)).trans hC,
      ht.trans (congrArg (c179E3NativeOrbitPoint Γ) h.1)⟩

end
end C179Cover
