/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3OriginalSubgroupInclusion
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! Appendix E: Actual E3 Transport Finite Index. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck Metric
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem c179_E3_ambient_hyperbolic_dist (A : PGL(2, ℝ)) (x y : ℍ) :
    dist (A • x) (A • y) = dist x y :=
  subgroup_dist (⊤ : Subgroup PGL(2, ℝ)) ⟨A,Subgroup.mem_top A⟩ x y

/-- Finite index of the actual conjugated guest within the actual host.
No normality and no quantitative host diameter hypothesis. -/
theorem c179_E3_actual_transport_finite_index
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Λ ℍ] {D : ℝ} (hΛ : DiamLe Λ D)
    (A : PGL(2, ℝ)) (v₀ : ℍ)
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    ((Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ).FiniteIndex := by
  let C := Λ.map (MulAut.conj A).toMonoidHom
  let K := C.subgroupOf Γ
  let z : ℍ := A • v₀
  let S : Set Γ := {b | dist z (b • z) ≤ D}
  have hS : S.Finite := by
    apply (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := z))
      (isCompact_closedBall z D)).subset
    intro b hb
    exact ⟨b • z,⟨z,by simp,rfl⟩,by simpa [S,dist_comm] using hb⟩
  have hRep (g : Γ) : ∃ β ∈ S, ((β⁻¹ : Γ) : Γ ⧸ K) = (g : Γ ⧸ K) := by
    let x : ℍ := A⁻¹ • (g⁻¹ • z)
    obtain ⟨l,hl⟩ := orbit_net Λ hΛ x v₀
    let p : PGL(2, ℝ) := A*(l:PGL(2, ℝ))*A⁻¹
    have hp : p ∈ C := Subgroup.mem_map_of_mem (MulAut.conj A).toMonoidHom l.property
    let k : Γ := ⟨p,hInc hp⟩
    have hk : k ∈ K := hp
    have hX : A • x = g⁻¹ • z := smul_inv_smul A (g⁻¹ • z)
    have hL : A • (l • v₀) = k • z := by
      change A • ((l:PGL(2, ℝ)) • v₀) =
        (A*(l:PGL(2, ℝ))*A⁻¹) • (A • v₀)
      rw [mul_smul,mul_smul,inv_smul_smul]
    have hNear : dist (g⁻¹ • z) (k • z) ≤ D := by
      have hD := c179_E3_ambient_hyperbolic_dist A x (l • v₀)
      rw [hX,hL] at hD
      exact hD.trans_le hl
    let β : Γ := k⁻¹*g⁻¹
    have hβ : β ∈ S := by
      change dist z ((k⁻¹*g⁻¹) • z) ≤ D
      have hD := subgroup_dist Γ k z ((k⁻¹*g⁻¹) • z)
      rw [smul_smul,mul_inv_cancel_left] at hD
      exact hD.symm.trans_le (by simpa only [dist_comm] using hNear)
    refine ⟨β,hβ,QuotientGroup.eq.mpr ?_⟩
    have hw : (β⁻¹)⁻¹*g = k⁻¹ := by dsimp only [β]; group
    rw [hw]
    exact K.inv_mem hk
  have hUniv : (Set.univ : Set (Γ ⧸ K)) ⊆
      (fun b : Γ => ((b⁻¹ : Γ) : Γ ⧸ K)) '' S := by
    intro Y _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective Y
    obtain ⟨β,hβ,hEq⟩ := hRep g
    exact ⟨β,hβ,hEq⟩
  have hF : (Set.univ : Set (Γ ⧸ K)).Finite := (hS.image _).subset hUniv
  let : Finite (Γ ⧸ K) := Set.finite_univ_iff.mp hF
  exact Subgroup.finiteIndex_of_finite_quotient (H := K)

end
end C179Cover
