/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Selected

/-!
# Supported subcomplexes of a marked presentation

A selected face is kept with its entire closed disk. The support
hypothesis puts the attaching loop on the retained edges, so that the
union of closed cells is also a union of open cells of the ambient CW
structure. The carrier is the originally specified subset of the space.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose.Marking
open Charts
universe u

variable {X : Type u} [TopologicalSpace X] {J L : Type}
  {a : Attachment X J 2} {r : J → FreeGroup L} (m : Marking a r)
  (F : Finset J) (B : Finset L)

/-- The cells selected by the specified subsets of relators and generators. -/
def retained (n : ℕ) : Set (Cell.{u} J L n) :=
  { c | match c with
  | .point _ => True
  | .edge l => l ∈ B
  | .face j => j ∈ F }

variable [T2Space X] [Finite L]

theorem retained_closed (n : ℕ) (c : retained.{u} F B n) :
    chart m n c.val '' closedBall 0 1 ⊆ m.selected F B := by
  rcases c with ⟨c,hc⟩
  rintro _ ⟨x,hx,rfl⟩
  change total m c x ∈ _
  rw [total_apply m c _ hx]
  cases c with
  | point _ => exact .inl (.inl rfl)
  | edge l => exact .inl (.inr ⟨⟨l,hc⟩,time ⟨x,hx⟩,rfl⟩)
  | face j => exact .inr ⟨⟨j,hc⟩,⟨x,hx⟩,rfl⟩

theorem retained_union (h : m.Supported F B) :
    (⋃ n, ⋃ c : retained.{u} F B n, chart m n c.val '' ball 0 1) = m.selected F B := by
  let A := ⋃ n, ⋃ c : retained.{u} F B n, chart m n c.val '' ball 0 1
  have inside {n : ℕ} (c : Cell.{u} J L n) (hc : c ∈ retained F B n) (z : Disk n)
      (hz : ‖z.val‖ < 1) : diskMap m n c z ∈ A := by
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨c,hc⟩,z.val,?_,total_apply m c _ z.property⟩⟩
    rwa [mem_ball,dist_zero_right]
  have base : m.pt.val ∈ A := inside (.point ()) trivial (diskCenter 0) (by
    change ‖(0 : Fin 0 → ℝ)‖ < 1
    rw [norm_zero]
    exact zero_lt_one)
  have graph : m.selectedGraph B ⊆ A := by
    rintro x (rfl | ⟨l,t,rfl⟩)
    · exact base
    obtain ⟨z,rfl⟩ := time_onto t
    rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
    · exact inside (.edge l.val) l.property z hz
    · rcases time_boundary z (by rwa [mem_sphere,dist_zero_right]) with ht|ht
      · rw [ht,(m.b.edge l.val).source]
        exact base
      · rw [ht,(m.b.edge l.val).target]
        exact base
  apply Subset.antisymm
  · exact iUnion_subset fun n => iUnion_subset fun c =>
      (image_mono ball_subset_closedBall).trans (m.retained_closed F B n c)
  · rintro x (hx | ⟨j,z,rfl⟩)
    · exact graph hx
    rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
    · exact inside (.face j.val) j.property z hz
    · change a.chart j.val z ∈ A
      rw [← square_uv z]
      rcases boundary_square z hz with hv|hs
      · rw [hv,m.bottom]
        exact graph (h j _)
      · rw [m.sides _ _ _ hs]
        exact base

variable [Finite J]

/-- The CW subcomplex with the selected cells when their attaching paths lie in the selected
graph. -/
def subcomplex (h : m.Supported F B) :
    letI := Charts.cw m; CWComplex.Subcomplex (Set.univ : Set X) := by
  letI := Charts.cw m
  exact CWComplex.Subcomplex.mk' univ (m.selected F B) (retained.{u} F B)
    (m.retained_closed F B) (m.retained_union F B h)

@[simp] theorem subcomplex_carrier (h : m.Supported F B) :
    letI := Charts.cw m; (m.subcomplex F B h).carrier = m.selected F B := rfl

end WhiteheadDirect.Rose.Marking
