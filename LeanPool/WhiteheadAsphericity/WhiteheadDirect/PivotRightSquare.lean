/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotRight
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotSquare

/-!
# The square on the new side of the common expansion

On each lifted disk both projections use the same time change. An
old edge labelled by the pivot is sent to a vertex, while a connector
is read in the chosen direction of that pivot.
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
    (T : (P.expandTarget H ess).Space.{u}) (g : P.ExpandedMap H ess S T)

theorem rightSquare (d : Scale (P.expandWords H) (m.newKeep i H)) :
    ∃ (q : C(S.A.stage.carrier, N.A.stage.carrier)) (r : C(T.A.stage.carrier, N.B.stage.carrier)),
      Function.Surjective q ∧ PathConnectedFibres q ∧ ForestCollapse r ∧ N.f.comp q = r.comp
        g.map := by
  obtain ⟨q, h, hq, paths, dq, eq⟩ := P.rightSource i H ess hi ho S N d
  let : CompactSpace N.B.disks.lower := Rose.compact_graph N.B.b
  let sign (l : Fin m.letters) := if l = m.X.letter i then (m.X.direction i).2 else true
  let F := N.B.b.asGraph sign
  obtain ⟨f⟩ := (m.baseNew i H hi ho).map T.G F
  let l : C(T.G.space, N.B.disks.lower) := f.f
  have keep (a) (ha : a ≠ m.X.letter i) (t) :
      l (T.G.path (.inl a) t) = N.B.b.edge a t := by
    refine (f.keep ⟨.inl a, mt (m.baseNew_mem_inl i H hi ho a).mp ha⟩ t).trans ?_
    change (N.B.b.asGraph sign).path a t = _
    rw [Rose.Bouquet.asGraph_path]
    simp [sign, ha]
    rfl
  have join (t) : l (T.G.path (.inr ()) t) =
      N.B.b.edge (m.X.letter i) (if (m.X.direction i).2 then t else σ t) := by
    refine (f.keep ⟨.inr (), m.baseNew_mem_inr i H hi ho ()⟩ t).trans ?_
    change (N.B.b.asGraph sign).path (m.X.letter i) t = _
    rw [Rose.Bouquet.asGraph_path]
    simp [sign]
    rfl
  have retained (a : m.pivotE i) (t : I) :
      (N.f.comp q) (S.A.base (S.G.path (m.includeE i a) t)).val =
        (N.B.b.edge (m.pivotLabel i (a, true)).1
          (if (m.pivotLabel i (a, true)).2 then t else σ t)).val := by
    rw [ContinuousMap.comp_apply, eq]
    exact (congrArg (fun x => N.f (N.A.base x).val) (h.keep_symm a t)).trans (N.edge (a, true) t)
  obtain ⟨r, hr, forest⟩ := g.square (N.f.comp q) N.B.disks f (Homeomorph.refl _) d
    (by
      rintro (a|v) t
      · let j := m.X.letter (m.X.label (a, true))
        let s := if (m.X.direction (m.X.label (a, true))).2 then t else σ t
        by_cases ha : j = m.X.letter i
        · have erase : l (T.G.path (.inl j) s) = N.B.pt :=
            f.erase ⟨_, (m.baseNew_mem_inl i H hi ho j).mpr ha⟩ s
          rw [ContinuousMap.comp_apply, eq]
          exact (congrArg (fun x => N.f (N.A.base x).val) (h.erase ⟨.inl a, ha⟩ t)).trans
            ((P.final_vertex i H ess hi ho N _).trans (congrArg Subtype.val erase.symm))
        · exact (retained (.inl ⟨a, ha⟩) t).trans (congrArg Subtype.val (keep j ha s).symm)
      · exact (retained (.inr v) t).trans (congrArg Subtype.val (join t).symm))
    (by intro j z; rw [ContinuousMap.comp_apply, dq]; exact N.disk j _)
  exact ⟨q, r, hq, paths, forest (m.baseNew_matching i H hi ho), hr⟩

end WhiteheadDirect.Model.Polygon
