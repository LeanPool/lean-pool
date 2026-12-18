/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause

/-!
# Projection across a family of reparametrized disks

A monotone change of time can identify points along the bottom of a
square but is injective on its interior. Compatible disk maps therefore
extend a graph map without adding any nontrivial fibres outside the graph.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

theorem projectDisks {X Y J K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Attachment X J 2) (b : Attachment Y K 2) (i : J ≃ K) (g : C(a.lower, b.lower))
    (time : J → C(I, I)) (mono : ∀ j, Monotone (time j))
    (zero : ∀ j, time j 0 = 0) (one : ∀ j, time j 1 = 1)
    (rim : ∀ j (z : Disk 2) (hz : ‖z.val‖ = 1),
      b.chart (i j) (Pause.phi (time j) z) = (g ⟨a.chart j z, a.boundary j z hz⟩).val) :
    ∃ q : C(X,Y),
      (∀ x : a.lower, q x.val = (g x).val) ∧
      (∀ j z, q (a.chart j z) = b.chart (i j) (Pause.phi (time j) z)) ∧
      (Function.Surjective g → Function.Surjective q) ∧
      ∀ x y, q x = q y ↔ x = y ∨
        ∃ u v : a.lower, u.val = x ∧ v.val = y ∧ g u = g v := by
  let d (j : J) := (b.chart (i j)).comp (Pause.phi (time j))
  obtain ⟨q,low,disks⟩ := Cells.glue a ((incl b.lower).comp g) d rim
  have chart (j : J) (z : Disk 2) :
      q (a.chart j z) = b.chart (i j) (Pause.phi (time j) z) := disks j z
  refine ⟨q,low,chart,?_,?_⟩
  · intro sur y
    obtain ⟨v|⟨k,w⟩,rfl⟩ := b.quotient.surjective y
    · obtain ⟨u,rfl⟩ := sur v
      exact ⟨u.val,low u⟩
    · obtain ⟨j,rfl⟩ := i.surjective k
      obtain ⟨z,rfl⟩ := Pause.surjective (time j) (zero j) (one j) w
      exact ⟨a.chart j z,chart j z⟩
  have off (x : X) (hx : x ∉ a.lower) :
      ∃ (j : J) (z : Disk 2), ‖z.val‖ < 1 ∧ ‖(Pause.phi (time j) z).val‖ < 1 ∧
        a.chart j z = x := by
    obtain ⟨v|⟨j,z⟩,rfl⟩ := a.quotient.surjective x
    · exact (hx v.property).elim
    · have hz := lt_of_le_of_ne (Attachment.disk_norm_le z) (fun h => hx (a.boundary j z h))
      exact ⟨j,z,hz,(Pause.interior_iff _ (mono j) (zero j) (one j) z).mpr hz,rfl⟩
  have mem (x : X) : q x ∈ b.lower ↔ x ∈ a.lower := by
    constructor
    · intro h
      by_contra hx
      obtain ⟨j,z,_,hz,rfl⟩ := off x hx
      rw [chart] at h
      exact b.interior (i j) _ hz h
    · intro hx
      exact (low ⟨x,hx⟩).symm ▸ (g ⟨x,hx⟩).property
  intro x y
  constructor
  · intro he
    have same : x ∈ a.lower ↔ y ∈ a.lower := by rw [← mem,← mem,he]
    by_cases hx : x ∈ a.lower
    · have hy := same.mp hx
      exact .inr ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,Subtype.ext
        ((low ⟨x,hx⟩).symm.trans (he.trans (low ⟨y,hy⟩)))⟩
    have hy : y ∉ a.lower := mt same.mpr hx
    obtain ⟨j,z,hz,hz',rfl⟩ := off x hx
    obtain ⟨k,w,_,hw',rfl⟩ := off y hy
    rw [chart,chart] at he
    obtain ⟨hk,eq⟩ := b.disjoint (i j) (i k) _ _ hz' hw' he
    obtain rfl := i.injective hk
    rcases (Pause.fibre_iff _ (mono j) z w).mp eq with rfl|⟨hv,_,_⟩
    · exact .inl rfl
    · have h : (Rose.square (Rose.U z) (Rose.Vt z)).val ∈ sphere 0 1 :=
        TwoSphere.pack_rim ⟨1,.inl hv⟩
      rw [Rose.square_uv,mem_sphere,dist_zero_right] at h
      exact (hz.ne h).elim
  · rintro (rfl|⟨u,v,rfl,rfl,h⟩)
    · rfl
    · exact (low u).trans ((congrArg (incl b.lower) h).trans (low v).symm)

end WhiteheadDirect
