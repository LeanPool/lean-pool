/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotSquare
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotLeft

/-!
# The square for the projection onto the original map

Both horizontal projections use the same change of time on every
expanded disk. The connecting edges are sent to original vertices
upstairs and to the bouquet point downstairs.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)
  (S : (P.expand H ess).Space.{u}) (T : (P.expandTarget H ess).Space.{u})
  (g : P.ExpandedMap H ess S T)

theorem leftSquare (d : Scale (P.expandWords H) (m.oldKeep H)) :
    ∃ (p : C(S.A.stage.carrier, m.src.carrier)) (r : C(T.A.stage.carrier, m.tgt.carrier)),
      ForestCollapse p ∧ m.f.comp p = r.comp g.map := by
  obtain ⟨p, hp, pd, pe, pv⟩ := P.leftSource H ess S d
  let : CompactSpace P.tgt.disks.lower := Rose.compact_graph P.tgt.marking.b
  let F := P.tgt.marking.b.asGraph (fun _ => true)
  obtain ⟨f⟩ := (m.baseOld H).map T.G F
  let l : C(T.G.space, P.tgt.disks.lower) := f.f
  have keep (a t) : l (T.G.path (.inl a) t) = P.tgt.marking.b.edge a t :=
    (f.keep_symm a t).trans (P.tgt.marking.b.asGraph_path (fun _ => true) a t)
  obtain ⟨r, hr, _⟩ := g.square (m.f.comp p) P.tgt.disks f (Homeomorph.refl _) d
    (by
      rintro (e|v) t
      · have h : p (S.A.base (S.G.path (.inl e) t)).val = m.walk P.src.edge (e, true) t :=
          pe (e, true) t
        rw [ContinuousMap.comp_apply, h, P.src.reads, P.signed]
        exact congrArg Subtype.val (keep (m.X.letter (m.X.label (e, true)))
          (if (m.X.direction (m.X.label (e, true))).2 then t else σ t)).symm
      · rw [ContinuousMap.comp_apply, pv, P.vertex_image ess]
        have erase : l (T.G.path (.inr ()) t) = P.tgt.marking.pt :=
          f.erase ⟨.inr (), rfl⟩ t
        exact congrArg Subtype.val erase.symm)
    (by intro j z; rw [ContinuousMap.comp_apply, pd, P.maps])
  exact ⟨p, r, hp, hr⟩

end WhiteheadDirect.Model.Polygon
