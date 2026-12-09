/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3NativeSheetCosets
public import LeanPool.C179Clock.C179Cover.ActualE3NativeFreeSmallBall
public import LeanPool.C179Clock.C179Cover.ActualE3TransportFiniteIndex
public import Mathlib.Topology.Covering.Basic

/-! Appendix E: Actual E3 Native Relative Cover. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck Metric Bundle Topology
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem c179_E3_actual_native_open_sheet_trivialization
    (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ)
    (U : Set ℍ) (hU : IsOpen U)
    (hSep : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' U) U) :
    let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
    let I := Γ ⧸ K
    let _ : TopologicalSpace I := ⊥
    let F := c179E3NativeQuotientMap Γ Λ A hInc
    ∃ t : Trivialization I F, t.baseSet = c179E3NativeOrbitPoint Γ '' U := by
  classical
  let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
  let I := Γ ⧸ K
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : Nonempty I := ⟨((1 : Γ) : Γ ⧸ K)⟩
  let : ContinuousConstSMul Γ ℍ := surfaceCont Γ
  let : ContinuousConstSMul Λ ℍ := surfaceCont Λ
  let : ContinuousConstSMul (PGL(2, ℝ)) ℍ :=
    ⟨fun p => (c179_E3_original_ambient_action_isometry p).continuous⟩
  let F := c179E3NativeQuotientMap Γ Λ A hInc
  let pΓ := c179E3NativeOrbitPoint Γ
  let pΛ := c179E3NativeOrbitPoint Λ
  let ψ (g : Γ) := c179E3NativeSheetLift Λ A (g:PGL(2, ℝ))
  let rep (i : I) : Γ := (Quotient.out i)⁻¹
  let V := pΓ '' U
  let sheet (i : I) : Set (HostSurface Λ) := ψ (rep i) '' U
  have hRep (i : I) : (((rep i)⁻¹ : Γ) : Γ ⧸ K) = i := by
    change ((((Quotient.out i)⁻¹)⁻¹ : Γ) : Γ ⧸ K) = i
    rw [inv_inv]
    exact Quotient.out_eq' i
  have hQΓ : IsOpenQuotientMap pΓ := MulAction.isOpenQuotientMap_quotientMk
  have hQΛ : IsOpenQuotientMap pΛ := MulAction.isOpenQuotientMap_quotientMk
  have hF : IsOpenQuotientMap F := c179_E3_native_quotient_map_open Γ Λ A hInc
  let : Nonempty (HostSurface Γ → HostSurface Λ) := ⟨Function.surjInv hF.surjective⟩
  have hProj (g : Γ) (x : ℍ) : F (ψ g x) = pΓ x :=
    c179_E3_native_sheet_lift_project Γ Λ A hInc g x
  have hSheetEq (a b : Γ) (x y : ℍ) (hx : x ∈ U) (hy : y ∈ U) :
      ψ a x = ψ b y ↔ x = y ∧ ((a⁻¹ : Γ) : Γ ⧸ K) = ((b⁻¹ : Γ) : Γ ⧸ K) :=
    c179_E3_native_sheet_inverse_left_coset_iff Γ Λ A hInc U hSep a b x y hx hy
  have hV : IsOpen V := hQΓ.isOpenMap U hU
  have hPsiOpen (g : Γ) : IsOpenMap (ψ g) :=
    hQΛ.isOpenMap.comp ((Homeomorph.smul A⁻¹).isOpenMap.comp
      (Homeomorph.smul (g:PGL(2, ℝ))).isOpenMap)
  have hOpenSheet (i : I) : IsOpen (sheet i) := hPsiOpen (rep i) U hU
  have hΓInj : Set.InjOn pΓ U := by
    intro x hx y hy hxy
    obtain ⟨g,hg⟩ := (c179_E3_original_orbit_point_eq Γ x y).mp hxy
    by_cases h : g = 1
    · simpa only [h,one_smul] using hg.symm
    · exact ((Set.disjoint_left.mp (hSep g h)) ⟨y,hy,hg⟩ hx).elim
  have hInj (i : I) : Set.InjOn F (sheet i) := by
    intro p hp q hq hEq
    obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,rfl⟩ := hq
    rw [hProj,hProj] at hEq
    exact congrArg (ψ (rep i)) (hΓInj hx hy hEq)
  have hSurj (i : I) : Set.SurjOn F (sheet i) V := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hq
    exact ⟨ψ (rep i) x,⟨x,hx,rfl⟩,hProj (rep i) x⟩
  have hOpenIff (i : I) {W : Set (HostSurface Γ)} (hW : W ⊆ V) :
      IsOpen W ↔ IsOpen (F ⁻¹' W ∩ sheet i) := by
    constructor
    · intro h
      exact (h.preimage hF.continuous).inter (hOpenSheet i)
    · intro h
      have hImg : F '' (F ⁻¹' W ∩ sheet i) = W := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx.1
        · intro hy
          obtain ⟨x,hx,hxy⟩ := hSurj i (hW hy)
          exact ⟨x,⟨(show F x ∈ W from hxy.symm ▸ hy),hx⟩,hxy⟩
      rw [← hImg]
      exact hF.isOpenMap _ h
  have hDisjoint : Pairwise (fun i j => Disjoint (sheet i) (sheet j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro w hwi hwj
    obtain ⟨x,hx,hxw⟩ := hwi
    obtain ⟨y,hy,hyw⟩ := hwj
    have h := ((hSheetEq (rep i) (rep j) x y hx hy).mp (hxw.trans hyw.symm)).2
    exact hij ((hRep i).symm.trans (h.trans (hRep j)))
  have hAll : F ⁻¹' V ⊆ ⋃ i : I, sheet i := by
    intro w hw
    obtain ⟨y,rfl⟩ := hQΛ.surjective w
    change F (pΛ y) ∈ pΓ '' U at hw
    obtain ⟨x,hx,hxy⟩ := hw
    have hMap : F (pΛ y) = pΓ (A • y) := rfl
    have hOrbit : pΓ (A • y) = pΓ x := hMap.symm.trans hxy.symm
    obtain ⟨g,hg⟩ := (c179_E3_original_orbit_point_eq Γ (A • y) x).mp hOrbit
    have hg' : (g:PGL(2, ℝ)) • x = A • y := hg
    have hLift : ψ g x = pΛ y := by
      change pΛ (A⁻¹ • ((g:PGL(2, ℝ)) • x)) = pΛ y
      rw [hg',inv_smul_smul]
    let i : I := ((g⁻¹ : Γ) : Γ ⧸ K)
    have hStep : ψ g x = ψ (rep i) x :=
      (hSheetEq g (rep i) x x hx hx).mpr ⟨rfl,(hRep i).symm⟩
    exact Set.mem_iUnion.mpr ⟨i,⟨x,hx,hStep.symm.trans hLift⟩⟩
  exact ⟨IsOpen.trivializationDiscrete (f := F) sheet V hV hOpenIff hInj hSurj hDisjoint hAll,rfl⟩

/-- Actual relative covering and exact coset type of every fiber, including
nonnormal translated guest subgroups. -/
theorem c179_E3_original_native_cover_and_coset_fibers
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    (A : PGL(2, ℝ)) (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    let F := c179E3NativeQuotientMap Γ Λ A hInc
    let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
    IsCoveringMap F ∧ ∀ q : HostSurface Γ, Nonempty ((Γ ⧸ K) ≃ (F ⁻¹' {q})) := by
  let F := c179E3NativeQuotientMap Γ Λ A hInc
  let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
  let I := Γ ⧸ K
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  have hEven (q : HostSurface Γ) : IsEvenlyCovered F q I := by
    obtain ⟨z,rfl⟩ := (show Function.Surjective (c179E3NativeOrbitPoint Γ) from
      Quotient.mk_surjective) q
    obtain ⟨r,hr,hSep,_⟩ := c179_E3_original_host_small_ball Γ z
    obtain ⟨e,he⟩ := c179_E3_actual_native_open_sheet_trivialization Γ Λ A hInc
      (ball z r) isOpen_ball hSep
    have hz : c179E3NativeOrbitPoint Γ z ∈ e.baseSet := by
      rw [he]
      exact ⟨z,mem_ball_self hr,rfl⟩
    exact IsEvenlyCovered.of_trivialization hz
  exact ⟨fun q => (hEven q).to_isEvenlyCovered_preimage,
    fun q => ⟨(hEven q).fiberHomeomorph.toEquiv⟩⟩

theorem c179_E3_original_native_cover_finite_fibers
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Λ ℍ] {D : ℝ} (hΛ : DiamLe Λ D) (v₀ : ℍ)
    (A : PGL(2, ℝ)) (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    let F := c179E3NativeQuotientMap Γ Λ A hInc
    IsCoveringMap F ∧ ∀ q : HostSurface Γ, Finite (F ⁻¹' {q}) := by
  let K := (Λ.map (MulAut.conj A).toMonoidHom).subgroupOf Γ
  let : K.FiniteIndex := c179_E3_actual_transport_finite_index Γ Λ hΛ A v₀ hInc
  have h := c179_E3_original_native_cover_and_coset_fibers Γ Λ A hInc
  refine ⟨h.1,?_⟩
  intro q
  obtain ⟨e⟩ := h.2 q
  exact Finite.of_injective e.symm e.symm.injective

end
end C179Cover
