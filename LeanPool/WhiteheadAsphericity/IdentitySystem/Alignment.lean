/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.ComponentRigidity
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Capping

/-!
Colored cap alignment. Adapted from OAI.KervaireRibbon.cap_alignment
(OpenAI, Apache 2.0). The disk type and its row now depend on the vertex.
The new pairing must also preserve the generator label.
-/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Equiv Equiv.Perm OAI.KervaireRibbon
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Reconnecting the two free ends preserves the color. -/
theorem suppress_color {D : Type} [DecidableEq D] (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (c : D → Fin m) (ht : ∀ d, c (θ d) = c d) {x y : D}
    (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) (hc : c x = c y) :
    ∀ d, c (suppress θ x y d) = c d := by
  intro d
  have hf := suppress_fixed_all θ hθ hxy hx hy
  by_cases hdx : d = x
  · rw [hdx, hf.1]
  by_cases hdy : d = y
  · rw [hdy, hf.2]
  by_cases hdp : d = θ x
  · subst d
    rw [(suppress_apply θ hθ hxy hx hdy hy).2.2.1, ht, ht, hc]
  exact (suppress_u_except θ hθ c hxy hx hy ((ht x).trans hc) hdx hdy hdp).trans (ht d)

/-- Align the potentials before erasing two consecutive opposite letters.
Only the component cut off from the marker needs the one-corner theorem. -/
theorem MarkedDiagram.capAlignment [Finite D] [Finite V]
    (M : MarkedDiagram rows D V) (h : OneCorner rows) {x y : D}
    (hxy : x ≠ y) (hsx : M.ribbon.σ x = y) (hsy : M.ribbon.σ y ≠ x)
    (hx : M.ribbon.θ x ≠ x) (hy : M.ribbon.θ y ≠ y)
    (hc : M.ribbon.color x = M.ribbon.color y) (hpair : M.ribbon.sign y = -M.ribbon.sign x)
    (hcx : M.ribbon.coeff x = 1)
    (hdisj : ∀ a, ¬ M.ribbon.σ.SameCycle (M.atlas.disk a) x)
    (hcover : ∀ d ∈ M.marker :: M.outer, M.ribbon.σ.SameCycle d x) :
    ∃ v : D → G, (∀ d, M.ribbon.coeff d = corner M.ribbon.σ M.ribbon.θ v d) ∧
      v (M.ribbon.θ y) = v x := by
  classical
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  let σ := M.ribbon.σ
  let θ := M.ribbon.θ
  let t := M.ribbon.sign
  let u := M.potential
  have hθ : ∀ d, θ (θ d) = d := M.ribbon.involutive
  have hp := M.ribbon.planar_iff.mp M.planar
  change σ x = y at hsx
  change σ y ≠ x at hsy
  change θ x ≠ x at hx
  change θ y ≠ y at hy
  by_cases hface : (σ*θ).SameCycle x (θ y)
  swap
  · obtain ⟨v, hv, he⟩ := align_distinct_faces σ θ hθ u hface
    exact ⟨v, fun d => (M.corners d).trans (congrFun hv d).symm, he⟩
  by_cases hpaired : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using (congrArg θ hpaired).symm
    exact ⟨u, M.corners, congrArg u hyx⟩
  have hyx : θ y ≠ x := fun h ↦ hpaired (by simpa only [hθ] using (congrArg θ h).symm)
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hsx.trans h.symm))
  let τ := swap x (σ y)*σ
  let σ' := erase (erase σ x) y
  let θ' := suppress θ x y
  let t' := capSign t x y
  have hcy : σ.SameCycle x (σ y) := (hsx ▸ SameCycle.rfl.apply_right).apply_right
  have hφ : (σ*θ).SameCycle x (σ y) := by simpa only [mul_apply, hθ] using hface.apply_right
  have hsep : ¬ components τ θ x (σ y) := planar_vertex_split_separates σ θ hsy.symm hcy hφ hp
  have hτx : τ x = y := by simp only [τ, mul_apply, hsx, swap_apply_of_ne_of_ne hxy.symm hzy.symm]
  have hrle : components σ' θ' ≤ components τ θ := by
    have hh := components_suppress τ θ hτx
    rw [← cap_vertex σ hxy hsx hsy] at hh
    exact ((le_joinPair _ _ _).trans (le_joinPair _ _ _)).trans_eq hh
  have hfix := suppress_apply θ hθ hxy hx hpaired hy
  have hs'x : σ' x = x := by
    dsimp only [σ']; rw [erase_apply _ _ _ hxy, erase_fixed, ite_eq_right hxy]
  have hs'y : σ' y = y := erase_fixed _ _
  have houtside (d : D) (hd : σ.SameCycle d x) (hdx : d ≠ x) (hdy : d ≠ y) :
      σ'.SameCycle d (σ y) := by
    apply (sameCycle_erase (erase σ x) (x := y) (d := d) (e := σ y) (by
      rw [erase_apply _ _ _ hxy.symm, ite_eq_right hsy]; exact hzy) hdy hzy).mpr
    apply (sameCycle_erase σ (x := x) (d := d) (e := σ y) (by rw [hsx]; exact hxy.symm) hdx hsy).mpr
    exact hd.trans hcy
  have hcovered : ∀ d, components σ' θ' (θ x) d → ∃ vi, M.atlas.disk vi = d := by
    intro d hd
    rcases M.cover d with h | h | h
    · exact h
    · have hdx : d ≠ x := fun he ↦ hx (components_eq_of_fixed σ' θ' hs'x hfix.1 ((components σ'
      θ').symm' (he ▸ hd))).symm
      have hdy : d ≠ y := fun he ↦ hpaired (components_eq_of_fixed σ' θ' hs'y hfix.2.1
        ((components σ' θ').symm' (he ▸ hd))).symm
      apply False.elim
      apply hsep
      exact (components τ θ).trans' ((le_sup_right : SameCycle.setoid θ ≤ components τ θ)
        SameCycle.rfl.apply_right)
        (hrle ((components σ' θ').trans' hd ((le_sup_left : SameCycle.setoid σ' ≤ components σ'
          θ') (houtside d (hcover d h) hdx hdy))))
    · change σ d = d ∧ θ d = d at h
      have hdx : d ≠ x := fun he ↦ hx (he ▸ h.2)
      have hdy : d ≠ y := fun he ↦ hy (he ▸ h.2)
      have hdp : d ≠ θ x := fun he ↦ hx (by simpa only [he, hθ] using h.2.symm)
      have hdq : d ≠ θ y := fun he ↦ hy (by simpa only [he, hθ] using h.2.symm)
      have hs'd : σ' d = d := by dsimp only [σ']; rw [cap_vertex_other σ hxy hsx hdx hdy, h.1,
        ite_eq_right hdx]
      have ht'd : θ' d = d := by dsimp only [θ']; rw [suppress_other θ hθ hdx hdy hdp hdq, h.2]
      exact False.elim (hdp (components_eq_of_fixed σ' θ' hs'd ht'd ((components σ' θ').symm' hd)))
  have disk_ne (a : Σ v, (rows (M.atlas.row v)).Pos) :
      M.atlas.disk a ≠ x ∧ M.atlas.disk a ≠ y := by
    constructor
    · exact fun he => hdisj a (he ▸ SameCycle.rfl)
    · intro he
      apply hdisj a
      change σ.SameCycle _ _
      rw [he, ← hsx]
      exact SameCycle.rfl.apply_left
  have disk_next (v : V) (i : (rows (M.atlas.row v)).Pos) :
      σ' (M.atlas.disk ⟨v, i⟩) = σ (M.atlas.disk ⟨v, i⟩) := by
    dsimp only [σ']
    rw [cap_vertex_other σ hxy hsx (disk_ne _).1 (disk_ne _).2, ite_eq_right]
    unfold σ
    rw [M.atlas.next]
    exact (disk_ne _).1
  let r : Ribbon G m D := {
    M.ribbon with
    σ := σ'
    θ := θ'
    sign := t'
    involutive := suppress_involutive θ hθ hxy hx hpaired hy
    sameColor := suppress_color θ hθ _ M.ribbon.sameColor hxy hx hy hc
    opposite := suppress_sign θ hθ t M.ribbon.opposite hxy hx hy hpair }
  let A : DiskAtlas rows V r := {
    row := M.atlas.row
    orient := M.atlas.orient
    polarity := M.atlas.polarity
    disk := M.atlas.disk
    next := fun v i => (disk_next v i).trans (M.atlas.next v i)
    color := M.atlas.color
    sign := fun v i => (capSign_other t (disk_ne _).1 (disk_ne _).2).trans (M.atlas.sign v i)
    corner := M.atlas.corner }
  have hup : u (θ x) = u y := by
    apply mul_inv_eq_one.mp
    have hh : u (θ x) * (u (σ x))⁻¹ = 1 := (M.corners x).symm.trans hcx
    rwa [hsx] at hh
  have hh := A.componentRigidity h
    (r.planar_iff.mpr (planar_cap σ θ hθ hxy hsx hsy hx hy hp)) u (θ x) hcovered (by
      intro d hd hne
      obtain ⟨⟨v, i⟩, rfl⟩ := hcovered d hd
      change M.ribbon.coeff _ = u (θ' _) * (u (σ' _))⁻¹
      rw [disk_next, suppress_u_except θ hθ u hxy hx hy hup (disk_ne _).1 (disk_ne _).2 hne]
      exact M.corners _)
  obtain ⟨⟨v, i⟩, hvi⟩ := hcovered (θ x) ((components σ' θ').refl _)
  have heq := (M.corners (θ x)).symm.trans hh
  change u (θ (θ x)) * (u (σ (θ x)))⁻¹ = u (θ' (θ x)) * (u (σ' (θ x)))⁻¹ at heq
  have hsp : σ' (θ x) = σ (θ x) := by simpa only [hvi] using disk_next v i
  rw [hsp, hθ, hfix.2.2.1] at heq
  exact ⟨u, M.corners, (mul_right_cancel heq).symm⟩

end IdentitySystem.Diagrams
