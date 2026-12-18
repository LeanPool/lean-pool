/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedBoundary

/-!
# Projection after a parallel edge is introduced

Each bigon projects by its longitudinal parameter. Old disks retain
their full parameters. On their boundary the extra name disappears.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Mixed
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {i : Fin m.dirs} {H : Finset (Fin m.positions)}
    {positive : 0 < (mixedEdges m.X i H).card} (S : (P.mixedPlan i H positive).Space.{u})

theorem source (q : C(S.G.space, EdgeMap.graph m.src.carrier))
    (qe : ∀ a t, q ((P.mixedPlan i H positive).walk S.G a t) =
       walkPoint P (m.forgetE i H a.1, a.2) t) :
    ∃ p : C(S.A.stage.carrier, m.src.carrier),
      (∀ a t, p (S.A.base ((P.mixedPlan i H positive).walk S.G a t)).val =
        m.walk P.src.edge (m.forgetE i H a.1, a.2) t) ∧
      (∀ j z, p (S.A.disks.chart (.inl j) z) = m.faceAt (P.face j) z) ∧
      (∀ e z, p (S.A.disks.chart (.inr e) z) =
        m.walk P.src.edge (e.val, m.plus e.val) (Bigon.clock z)) ∧
      ∀ x, p (S.A.base x).val = (q x).val := by
  let l : C(S.A.disks.lower, m.src.carrier) :=
    (incl (EdgeMap.graph m.src.carrier)).comp (q.comp ⟨_, S.A.base.symm.continuous⟩)
  let d : ((Σ j : Fin m.faces, Fin (m.X.k j)) ⊕ ↥(mixedEdges m.X i H)) → C(Disk 2, m.src.carrier) :=
    Sum.elim (fun j => ⟨_, continuous_chart m.src (P.face j)⟩)
      (fun e => (m.walk P.src.edge (e.val, m.plus e.val)).comp Bigon.clock)
  have hl (x : S.A.disks.lower) a t
      (eq : x.val = (S.A.base ((P.mixedPlan i H positive).walk S.G a t)).val) :
      l x = m.walk P.src.edge (m.forgetE i H a.1, a.2) t := by
    change (q (S.A.base.symm x)).val = _
    rw [show x = _ from Subtype.ext eq, S.A.base.symm_apply_apply, qe, walk_old]
  have rim (j) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨S.A.disks.chart j z, S.A.disks.boundary j z hz⟩ := by
    cases j with
    | inl j =>
      obtain ⟨a, t, hx, he⟩ := old S j z hz
      exact he.trans (hl _ a t hx).symm
    | inr e =>
      obtain ⟨a, ha, hx⟩ := bigon S e z hz
      rw [hl _ (a, m.plus e.val) (Bigon.clock z) hx]
      simp only [ha]
      rfl
  obtain ⟨p, low, disk⟩ := Cells.glue S.A.disks l d rim
  refine ⟨p, fun a t => (low _).trans (hl _ a t rfl), fun j => disk (.inl j),
    fun e => disk (.inr e), ?_⟩
  intro x
  refine (low (S.A.base x)).trans ?_
  change (q (S.A.base.symm (S.A.base x))).val = _
  rw [S.A.base.symm_apply_apply]

end WhiteheadDirect.Model.Polygon.Mixed
