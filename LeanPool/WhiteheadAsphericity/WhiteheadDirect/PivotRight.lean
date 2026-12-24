/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotFinal
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanLoops
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanDrop

/-!
# Projection of the expanded source onto the new polygonal space
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H)
    (S : (P.expand H ess).Space.{u}) (N : (P.finalPlan i H ess hi ho).Space.{u})

theorem rightSource (d : Scale (P.expandWords H) (m.newKeep i H)) :
    ∃ (q : C(S.A.stage.carrier, N.A.stage.carrier))
      (g : (m.pivotDrop i H).Map S.G N.G), Function.Surjective q ∧ PathConnectedFibres q ∧
      (∀ j z, q (S.A.disks.chart j z) = N.A.disks.chart j (Pause.phi (d.time j.1) z)) ∧
      ∀ x, q (S.A.base x).val = (N.A.base (g.f x)).val := by
  obtain ⟨g⟩ := (m.pivotDrop i H).map S.G N.G
  have rim : S.Compatible g N.A.disks N.A.base (Equiv.refl _) d := by
    refine S.compatible_of_intervals g N.A.disks N.A.base (Equiv.refl _) d
      (P.new_list i H ess) (m.pivot_erased i H) ?_ N.sides
    intro j k p u v w t s h
    have own := (P.pivot_mem i H j p).mp (by simp [w])
    have eq := m.pivot_lift i H p k.val (by rw [own]; exact k.isLt)
    refine (N.bottom j k p u v w t s h).trans ?_
    change (N.A.base ((P.finalPlan i H ess hi ho).walk N.G (m.pivotEnds i H p k.val) t)).val =
      (N.A.base (g.f ((P.expand H ess).walk S.G (m.expandEnds H (m.includePos i H p) k.val) t))).val
    rw [← eq]
    exact congrArg (fun x => (N.A.base x).val)
      (g.keep_symm (m.pivotEnds i H p k.val).1
        (if (m.pivotEnds i H p k.val).2 then t else σ t)).symm
  obtain ⟨q, hq, chart, sur, paths, _⟩ := S.drop g N.A.disks N.A.base (Equiv.refl _) d rim
  exact ⟨q, g, sur, paths, chart, hq⟩

theorem final_vertex (v : m.pivotV i H) :
    N.f (N.A.base (N.G.point v)).val = N.B.pt.val := by
  obtain ⟨⟨a, b⟩, rfl⟩ := m.pivotPoint_onto i H v
  have eq := N.edge (.inr a, !b) 0
  rw [Plan.walk_zero] at eq
  have vert : (P.finalPlan i H ess hi ho).vertex (.inr a, !b) =
      m.pivotPoint i H (a, b) := by cases b <;> rfl
  rw [vert] at eq
  refine eq.trans (congrArg Subtype.val ?_)
  split
  · exact (N.B.b.edge _).source
  · rw [unitInterval.symm_zero]
    exact (N.B.b.edge _).target

end WhiteheadDirect.Model.Polygon
