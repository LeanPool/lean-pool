/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.ComponentFibers

-- Local excerpt: only the geometry independent of the relator is used.

/-!
# Ribbon capping and reindexing

Changing face gauges preserves corner labels. We prove the capping operation
preserves planarity and that ribbon invariants are unchanged by reindexing.
-/

@[expose] public section

namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

/-- The coefficient on the corner immediately following a dart. -/
def corner (σ θ : Perm D) (u : D → A) (d : D) : A := u (θ d) * (u (σ d))⁻¹

omit [Fintype D] [DecidableEq D] in
lemma corner_gauge (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u c : D → A) (hc : ∀ d, c ((σ * θ) d) = c d) :
    corner σ θ (fun d ↦ u d * c d) = corner σ θ u := by
  funext d
  have h := hc (θ d)
  simp only [mul_apply,hθ] at h
  simp only [corner,h,mul_inv_rev]
  group

omit [DecidableEq D] [Fintype D] in
/-- Independent face gauges can align two vertices precisely when the two
 relevant faces are distinct. -/
lemma align_distinct_faces (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {p q : D} (hpq : ¬ (σ*θ).SameCycle p q) :
    ∃ v : D → A, corner σ θ v = corner σ θ u ∧ v q = v p := by
  classical
  let φ := σ*θ
  let c : D → A := fun d ↦ if φ.SameCycle d q then (u q)⁻¹*u p else 1
  have hc (d : D) : c (φ d) = c d := by simp only [c,sameCycle_apply_left]
  refine ⟨fun d ↦ u d * c d,corner_gauge σ θ hθ u c hc,?_⟩
  simp only [c,φ,SameCycle.rfl,ite_true,ite_eq_right hpq,mul_one]
  group

omit [DecidableEq D] in
lemma planar_symm (σ θ : Perm D) : planar σ θ ↔ planar θ σ := by
  have hn : numCycles (σ*θ) = numCycles (θ*σ) := by
    have hh := numCycles_conj (σ*θ) σ⁻¹
    simpa only [inv_inv,mul_assoc,inv_mul_cancel_left] using hh.symm
  have hc : components σ θ = components θ σ := sup_comm _ _
  unfold planar
  rw [hn,hc]
  omega

omit [Fintype D] in
lemma cap_vertex (σ : Perm D) {x y : D} (hxy : x ≠ y) (hs : σ x = y) (hz : σ y ≠ x) :
    erase (erase σ x) y = swap x y * (swap x (σ y) * σ) := by
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hs.trans h.symm))
  unfold erase
  rw [hs]
  change swap y (swap x y (σ y)) * (swap x y * σ) = _
  rw [swap_apply_of_ne_of_ne hz hzy]
  have hg : swap y (σ y) * swap x y = swap x y * swap x (σ y) := by
    ext d
    by_cases hd : d = x
    · subst d
      simp only [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hz hzy]
    by_cases hd' : d = y
    · subst d
      simp only [mul_apply,swap_apply_right,swap_apply_of_ne_of_ne hxy hz.symm,
        swap_apply_of_ne_of_ne hxy.symm hzy.symm]
    by_cases hd'' : d = σ y
    · subst d
      simp only [mul_apply,swap_apply_of_ne_of_ne hz hzy,swap_apply_right,swap_apply_left]
    · simp only [mul_apply,swap_apply_of_ne_of_ne hd hd',swap_apply_of_ne_of_ne hd' hd'',
        swap_apply_of_ne_of_ne hd hd'']
  rw [← mul_assoc,hg,mul_assoc]

omit [Fintype D] in
lemma cap_vertex_other (σ : Perm D) {x y d : D} (hxy : x ≠ y) (hs : σ x = y)
    (hdx : d ≠ x) (hdy : d ≠ y) :
    erase (erase σ x) y d = if σ d = x then σ y else σ d := by
  have hsy : σ d ≠ y := fun h ↦ hdx (σ.injective (h.trans hs.symm))
  rw [erase_apply _ _ _ hdy,erase_apply _ _ _ hdx]
  by_cases hdx' : σ d = x
  · rw [ite_eq_left hdx',hs,ite_eq_left rfl,erase_apply _ _ _ hxy.symm]
    by_cases hyx : σ y = x
    · rw [ite_eq_left hyx,hs,hyx]
      exact (hdy (σ.injective (hdx'.trans hyx.symm))).elim
    · rw [ite_eq_right hyx,ite_eq_left hdx']
  · rw [ite_eq_right hdx',ite_eq_right hsy,ite_eq_right hdx']

lemma planar_cap (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hs : σ x = y) (hz : σ y ≠ x)
    (hx : θ x ≠ x) (hy : θ y ≠ y) (hp : planar σ θ) :
    planar (erase (erase σ x) y) (suppress θ x y) := by
  let τ := swap x (σ y) * σ
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hs.trans h.symm))
  have hτx : τ x = y := by simp only [τ,mul_apply,hs,swap_apply_of_ne_of_ne hxy.symm hzy.symm]
  have hτy : τ y = x := by simp [τ]
  have hcy : σ.SameCycle x (σ y) := (hs ▸ SameCycle.rfl.apply_right).apply_right
  have hτp := planar_vertex_split σ θ hz.symm hcy hp
  rw [cap_vertex σ hxy hs hz]
  by_cases ht : θ x = y
  · have ht' : suppress θ x y = swap x y * θ := by
      simp only [suppress,ht,swap_self]
      change swap x y * (1 * θ * 1) = _
      simp only [one_mul,mul_one]
    rw [ht']
    have htp := planar_vertex_split θ τ hxy (ht ▸ SameCycle.rfl.apply_right)
      ((planar_symm _ _).mp hτp)
    exact planar_vertex_split τ (swap x y*θ) hxy (hτx ▸ SameCycle.rfl.apply_right)
      ((planar_symm _ _).mp htp)
  · exact planar_suppress τ θ hθ hxy hτx hτy hx ht hy hτp

omit [Fintype D] [Group A] in
lemma suppress_u (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y)
    (hup : u (θ x) = u y) (huq : u (θ y) = u x) {d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    u (suppress θ x y d) = u (θ d) := by
  by_cases ht : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using congrArg θ ht |>.symm
    have he : suppress θ x y = swap x y * θ := by
      simp only [suppress,ht,swap_self]
      change swap x y * (1 * θ * 1) = _
      simp only [one_mul,mul_one]
    rw [he,mul_apply,swap_apply_of_ne_of_ne]
    · exact fun h ↦ hdy (by simpa only [hθ,ht] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ,hyx] using congrArg θ h)
  · have hh := suppress_apply θ hθ hxy hx ht hy
    by_cases hd : d = θ x
    · subst d; rw [hh.2.2.1,hθ,huq]
    by_cases hd' : d = θ y
    · subst d; rw [hh.2.2.2,hθ,hup]
    rw [suppress_other θ hθ hdx hdy hd hd']

omit [Fintype D] in
lemma corner_cap (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hs : σ x = y)
    (hx : θ x ≠ x) (hy : θ y ≠ y) (hc : corner σ θ u x = 1) (huq : u (θ y) = u x)
    {d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    corner (erase (erase σ x) y) (suppress θ x y) u d =
      if σ d = x then corner σ θ u d * corner σ θ u y else corner σ θ u d := by
  have hup : u (θ x) = u y := by
    have hh : u (θ x) * (u y)⁻¹ = 1 := by simpa only [corner,hs] using hc
    exact mul_inv_eq_one.mp hh
  unfold corner
  rw [suppress_u θ hθ u hxy hx hy hup huq hdx hdy,cap_vertex_other σ hxy hs hdx hdy]
  split_ifs with hd
  · rw [hd,huq]
    group
  · rfl
end

section
open Equiv Equiv.Perm
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] [DecidableEq D] [Fintype D] in
lemma components_map (e : D → B) (σ θ : Perm D) (σ' θ' : Perm B)
    (hs : ∀ d, e (σ d) = σ' (e d)) (ht : ∀ d, e (θ d) = θ' (e d))
    {x y : D} (h : components σ θ x y) : components σ' θ' (e x) (e y) := by
  classical
  have hl : components σ θ ≤ (components σ' θ').comap e := by
    apply sup_le
    · apply cycle_le_of_step
      intro d
      change components σ' θ' (e (σ d)) (e d)
      rw [hs]
      exact (le_sup_left : SameCycle.setoid σ' ≤ components σ' θ') SameCycle.rfl.apply_left
    · apply cycle_le_of_step
      intro d
      change components σ' θ' (e (θ d)) (e d)
      rw [ht]
      exact (le_sup_right : SameCycle.setoid θ' ≤ components σ' θ') SameCycle.rfl.apply_left
  exact hl h

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
lemma components_equiv (e : D ≃ B) (σ θ : Perm D) (x y : D) :
    components (e.permCongrHom σ) (e.permCongrHom θ) (e x) (e y) ↔ components σ θ x y := by
  classical
  constructor
  · intro h
    have hh := components_map e.symm _ _ σ θ (by intro d; simp [Equiv.permCongrHom])
      (by intro d; simp [Equiv.permCongrHom]) h
    simpa only [e.symm_apply_apply] using hh
  · exact components_map e σ θ _ _ (fun d ↦ by simp [Equiv.permCongrHom])
      (fun d ↦ by simp [Equiv.permCongrHom])

omit [DecidableEq B] [DecidableEq D] in
lemma classes_components_equiv (e : D ≃ B) (σ θ : Perm D) :
    classes (components (e.permCongrHom σ) (e.permCongrHom θ)) = classes (components σ θ) := by
  classical
  symm
  exact Fintype.card_congr (Quotient.congr e (fun x y ↦ (components_equiv e σ θ x y).symm))

omit [DecidableEq B] [DecidableEq D] in
lemma planar_equiv (e : D ≃ B) (σ θ : Perm D) :
    planar (e.permCongrHom σ) (e.permCongrHom θ) ↔ planar σ θ := by
  classical
  unfold planar
  rw [← map_mul]
  have hnum (τ : Perm D) : numCycles (e.permCongrHom τ) = numCycles τ := numCycles_equiv e τ
  rw [hnum σ,hnum θ,hnum (σ*θ),classes_components_equiv]
  rw [Fintype.card_congr e]

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
lemma connected_equiv (e : D ≃ B) (σ θ : Perm D) (hc : components σ θ = ⊤) :
    components (e.permCongrHom σ) (e.permCongrHom θ) = ⊤ := by
  classical
  apply top_unique
  intro x y _
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  apply (components_equiv e σ θ x y).mpr
  rw [hc]
  trivial
end

end KervaireRibbon
end
end OAI
