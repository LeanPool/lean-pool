/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotLists
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanDrop
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OriginalGraph

/-!
# The original source as a quotient of the expanded source

Every connecting edge maps to its old vertex. All original oriented
edges retain their parameters. The corresponding change of time on each
expanded disk thus forgets exactly the inserted positions.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)
  (S : (P.expand H ess).Space.{u}) (d : Scale (P.expandWords H) (m.oldKeep H))

theorem leftSource :
    ∃ p : C(S.A.stage.carrier, m.src.carrier), ForestCollapse p ∧
      (∀ j z, p (S.A.disks.chart j z) = m.faceAt (P.face j) (Pause.phi (d.time j.1) z)) ∧
      (∀ (a : m.End) t, p (S.A.base ((P.expand H ess).walk S.G (.inl a.1, a.2) t)).val =
        m.walk P.src.edge a t) ∧
      (∀ v t, p (S.A.base (S.G.path (.inr v) t)).val = m.vertexPoint v) := by
  let F := P.originalGraph
  let b := actualAttachment (X := m.src.carrier) 2 m.src.dim
  let base : F.space ≃ₜ b.lower := Homeomorph.refl _
  obtain ⟨g⟩ := (m.oldDrop H).map S.G F
  have edge (a : m.End) (t : I) :
      (base (g.f ((P.expand H ess).walk S.G (.inl a.1, a.2) t))).val =
        m.walk P.src.edge a t := by
    exact (congrArg (fun x => (base x).val)
      (g.keep_symm a.1 (if a.2 then t else σ t))).trans (walk_old P a t)
  have rim : S.Compatible g b base P.face d := by
    refine S.compatible_of_intervals g b base P.face d (P.old_list H ess) ?_ ?_ ?_
    · rintro (p|p) t ht h
      · cases h
      · exact trivial
    · intro j k p u v word t s hr
      exact (P.bottom j k p u v word t s hr).trans (edge (m.disks.endAt p k.val) t).symm
    · intro a s r h
      obtain ⟨j, rfl⟩ := P.face.surjective a
      exact P.sides j s r h
  obtain ⟨p, hp, hd, _, _, hf⟩ := S.drop g b base P.face d rim
  refine ⟨p, hf (m.old_matching H), hd, fun a t => (hp _).trans (edge a t), ?_⟩
  intro v t
  have he := g.erase ⟨.inr v, trivial⟩ t
  exact (hp _).trans (congrArg (fun x => (base x).val) he)

end WhiteheadDirect.Model.Polygon
