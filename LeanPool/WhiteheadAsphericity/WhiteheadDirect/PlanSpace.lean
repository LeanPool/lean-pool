/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanLabels
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanLoops
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceAttach

/-!
# Realizing a finite polygonal plan

Map the source graph onto the labelled bouquet, then extend over the
disks by the identity on their parameter squares. Every target disk has
a copy in the source. The interval formulas include all endpoints, so
the extensions agree on the entire attaching circle.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Plan
universe u

variable {V E L J R K : Type} (W : Plan V E L J R K)

private theorem portion (j : J) (s : I) :
    ∃ p u v, ∃ t : I, W.w j = u ++ p :: v ∧
      (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) :=
  Model.Polygon.divide _ (W.positions_ne j) _ (mul_nonneg s.property.1 (Nat.cast_nonneg _))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) s.property.2)

theorem space_based [Finite V] [Finite E] [Finite J] [Finite K] [Finite L]
    [Nonempty V] : ∃ S : Space.{u} W, ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val := by
  obtain ⟨G⟩ := graphSpace.{u} W.vertex
  obtain ⟨H, closed, walk⟩ := W.loops G
  let r := newRim H closed
  obtain ⟨A⟩ := G.attachDisks r
  obtain ⟨B⟩ := wordRose.{u} W.word W.word_nonempty
  obtain ⟨f, onto, pt, edge⟩ := W.graph_labels G B
  have loops (j : Σ j, Fin (W.k j)) (s : I) :
      f (H (W.face j) (1, s)) = B.loop j.1 s := by
    obtain ⟨p, u, v, t, word, time⟩ := W.portion j.1 s
    have own := (W.cycle.mem j.1 p).mp (by simp [word])
    have hk : j.2.val < W.k (W.owner p) := by rw [own]; exact j.2.isLt
    rw [walk j.1 j.2 p u v word t s time, edge, W.reads p j.2.val hk,
      W.word_interval B j.1 p u v word t s time]
  let l : C(A.disks.lower, B.stage.carrier) :=
    ⟨fun x => (f (A.base.symm x)).val,
      continuous_subtypeVal.comp (f.continuous.comp A.base.symm.continuous)⟩
  let d (i : K) := B.disks.chart (W.face.symm i).1
  have rim (i : K) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d i z = l ⟨A.disks.chart i z, A.disks.boundary i z hz⟩ := by
    obtain ⟨j, rfl⟩ := W.face.surjective i
    let y : Period.S := ⟨z.val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    obtain ⟨s, t, eq, side⟩ := rimSlide_coords y
    have he : z = Rose.square s t := Subtype.ext eq
    change B.disks.chart (W.face.symm (W.face j)).1 z =
      (f (A.base.symm (Cells.attach A.disks (W.face j) y))).val
    rw [A.attach, A.base.symm_apply_apply, W.face.symm_apply_apply, he]
    change _ = (f (newRim H closed (W.face j) y)).val
    by_cases ht : t = 0
    · subst t
      rw [newRim_bottom H closed _ s y eq, loops, B.bottom]
    · have h : s = 0 ∨ s = 1 ∨ t = 1 :=
        side.imp_right fun h => h.imp_right fun h => h.resolve_right ht
      rw [newRim_sides H closed _ s t y eq h, loops, (B.loop j.1).source, B.sides _ _ _ h]
  obtain ⟨g, low, disk⟩ := Cells.glue A.disks l d rim
  have maps (j : Σ j, Fin (W.k j)) (z : Disk 2) :
      g (A.disks.chart (W.face j) z) = B.disks.chart j.1 z := by
    refine (disk (W.face j) z).trans ?_
    simp only [d, W.face.symm_apply_apply]
  have graph (x : G.space) : g (A.base x).val = (f x).val := by
    refine (low (A.base x)).trans ?_
    change (f (A.base.symm (A.base x))).val = _
    rw [A.base.symm_apply_apply]
  have bottom (i : K) (s : I) : A.disks.chart i (Rose.square s 0) = (A.base (H i (1, s))).val := by
    let y : Period.S := ⟨_, rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact congrArg Subtype.val ((A.attach i y).trans
      (congrArg A.base (newRim_bottom H closed i s y rfl)))
  refine ⟨⟨G, r, A, B, g, ?_, ?_, maps, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x|⟨j, z⟩, rfl⟩ := B.disks.quotient.surjective y
    · obtain ⟨a, rfl⟩ := onto x
      exact ⟨_, graph a⟩
    · exact ⟨_, maps ⟨j, ⟨0, W.pos j⟩⟩ z⟩
  · intro a t
    rw [graph, edge]
  · intro j k p u v word t s time
    rw [bottom, walk j k p u v word t s time]
  · intro i s t side
    let y : Period.S := ⟨_, rimSlide_mem s t
      (side.imp_right fun h => h.imp_right Or.inl)⟩
    rw [bottom]
    exact congrArg Subtype.val ((A.attach i y).trans
      (congrArg A.base (newRim_sides H closed i s t y rfl side)))
  · intro i
    exact (graph _).trans (congrArg Subtype.val (pt i))

theorem space [Finite V] [Finite E] [Finite J] [Finite K] [Finite L]
    [Nonempty V] : Nonempty (Space.{u} W) :=
  ⟨W.space_based.choose⟩

end WhiteheadDirect.Plan
