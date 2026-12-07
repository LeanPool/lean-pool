/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeQuotientPortMap
import Mathlib.Tactic.Group

/-! Appendix E: Actual E3 Native Sheet Cosets. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck
open C179Analytic.QuotientPortPairDescent (project)
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The guest-quotient point obtained by transporting a host lift through a chosen sheet. -/
def c179E3NativeSheetLift (Λ : Subgroup PGL(2, ℝ)) (A g : PGL(2, ℝ)) (x : ℍ) :
    HostSurface Λ :=
  project Λ (A⁻¹ • (g • x))

theorem c179_E3_native_sheet_lift_project
    (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (g : Γ) (x : ℍ) :
    c179E3NativeQuotientMap Γ Λ A hInc (c179E3NativeSheetLift Λ A (g:PGL(2, ℝ)) x) =
      project Γ x := by
  rw [c179E3NativeSheetLift,c179_E3_native_quotient_map_mk,smul_inv_smul]
  exact c179_E3_original_orbit_point_smul Γ g x

theorem c179_E3_native_sheet_coset_iff
    (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (U : Set ℍ)
    (hSep : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' U) U)
    (a b : Γ) (x y : ℍ) (hx : x ∈ U) (hy : y ∈ U) :
    c179E3NativeSheetLift Λ A (a:PGL(2, ℝ)) x =
        c179E3NativeSheetLift Λ A (b:PGL(2, ℝ)) y ↔
      x = y ∧ a*b⁻¹ ∈ (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ := by
  let C := Λ.map (MulAut.conj A).toMonoidHom
  let K := C.subgroupOf Γ
  constructor
  · intro he
    obtain ⟨l,hl⟩ := (c179_E3_original_orbit_point_eq Λ
      (A⁻¹ • ((a:PGL(2, ℝ)) • x)) (A⁻¹ • ((b:PGL(2, ℝ)) • y))).mp he
    have hkC : A*(l:PGL(2, ℝ))*A⁻¹ ∈ C :=
      Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom l.property
    let k : Γ := ⟨A*(l:PGL(2, ℝ))*A⁻¹,hInc hkC⟩
    have hk : k ∈ K := hkC
    have hkl : k • (b • y) = a • x := by
      have ht := congrArg (fun z : ℍ => A • z) hl
      change A • ((l:PGL(2, ℝ)) • (A⁻¹ • ((b:PGL(2, ℝ)) • y))) =
        A • (A⁻¹ • ((a:PGL(2, ℝ)) • x)) at ht
      rw [smul_inv_smul] at ht
      change (A*(l:PGL(2, ℝ))*A⁻¹) • ((b:PGL(2, ℝ)) • y) = (a:PGL(2, ℝ)) • x
      rw [mul_smul,mul_smul]
      exact ht
    have hs : (a⁻¹*k*b) • y = x := by
      rw [mul_smul,mul_smul,hkl,inv_smul_smul]
    have hOne : a⁻¹*k*b = 1 := by
      by_contra hn
      exact (Set.disjoint_left.mp (hSep _ hn)) ⟨y,hy,hs⟩ hx
    have hab : a*b⁻¹ = k := by
      calc
        _ = a*1*b⁻¹ := by rw [mul_one]
        _ = a*(a⁻¹*k*b)*b⁻¹ := by rw [hOne]
        _ = _ := by group
    rw [hOne,one_smul] at hs
    exact ⟨hs.symm,hab.symm ▸ hk⟩
  · rintro ⟨hxy,hm⟩
    subst y
    change ((a:PGL(2, ℝ))*(b:PGL(2, ℝ))⁻¹) ∈ C at hm
    obtain ⟨l,hl,hk⟩ := Subgroup.mem_map.mp hm
    have hLabel : A*l*A⁻¹ = (a:PGL(2, ℝ))*(b:PGL(2, ℝ))⁻¹ := hk
    apply (c179_E3_original_orbit_point_eq Λ _ _).mpr
    refine ⟨⟨l,hl⟩,?_⟩
    apply (c179_E3_original_ambient_action_isometry A).injective
    change A • (l • (A⁻¹ • ((b:PGL(2, ℝ)) • x))) = A • (A⁻¹ • ((a:PGL(2, ℝ)) • x))
    rw [smul_inv_smul]
    calc
      _ = (A*l*A⁻¹) • ((b:PGL(2, ℝ)) • x) := by rw [mul_smul,mul_smul]
      _ = _ := by rw [hLabel,mul_smul,inv_smul_smul]

theorem c179_E3_native_sheet_inverse_left_coset_iff
    (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (U : Set ℍ)
    (hSep : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' U) U)
    (a b : Γ) (x y : ℍ) (hx : x ∈ U) (hy : y ∈ U) :
    let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
    c179E3NativeSheetLift Λ A (a:PGL(2, ℝ)) x =
        c179E3NativeSheetLift Λ A (b:PGL(2, ℝ)) y ↔
      x = y ∧ ((a⁻¹ : Γ) : Γ ⧸ K) = ((b⁻¹ : Γ) : Γ ⧸ K) := by
  dsimp only
  rw [QuotientGroup.eq,inv_inv]
  exact c179_E3_native_sheet_coset_iff Γ Λ A hInc U hSep a b x y hx hy

end
end C179Cover
