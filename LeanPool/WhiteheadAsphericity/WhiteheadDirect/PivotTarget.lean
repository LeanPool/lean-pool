/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotBaseVertex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotExpand
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanSpace

/-!
# The expanded target of a pivot

Give the target the same cut as the lifted graph, with one copy of each
expanded disk. Projecting the source vertices to the side coordinate
respects the joining law. With the same subdivision in both graphs, the
map extends to the disks by the identity on the parameter square.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)

include P ess in
theorem baseJoin (p : m.expandPos H) :
    m.baseVertex H (reverseEnd (m.expandStart H p)) =
      m.baseVertex H (m.expandStart H ((P.expandCycle H).next p)) := by
  have reads (q : m.expandPos H) :
      m.expandLabel (m.expandEnds H q 0) = m.expandStart H q :=
    (P.expand H ess).reads q 0 (m.pos _)
  have h : (m.expandVertex H (reverseEnd (m.expandEnds H p 0))).2 =
      (m.expandVertex H (m.expandEnds H ((P.expandCycle H).next p) 0)).2 :=
    congrArg Prod.snd ((P.expand H ess).joins p 0 (m.pos _))
  rwa [← m.baseVertex_label, ← m.baseVertex_label, m.baseLabel_reverse, reads, reads] at h

/-- The extra edge of the expanded target goes between its two vertices.
The disk indexed by a face uses precisely its expanded word. -/
def expandTarget (ess : m.Essential) :
    Plan Bool (Fin m.letters ⊕ Unit) (Fin m.letters ⊕ Unit)
      (Fin m.faces) (m.expandPos H) (Fin m.faces) where
  vertex := m.baseVertex H
  label := id
  start := m.expandStart H
  ends p _ := m.expandStart H p
  owner := m.expandOwner H
  k _ := 1
  face := {
    toFun := Sigma.fst
    invFun := fun j => ⟨j, 0⟩
    left_inv := by
      rintro ⟨j, k⟩
      rw [Subsingleton.elim k 0]
    right_inv := fun _ => rfl }
  w := P.expandWords H
  cycle := P.expandCycle H
  nodup := (P.expand H ess).nodup
  pos _ := Nat.zero_lt_one
  consistent _ _ := rfl
  reads _ _ _ := rfl
  joins p _ _ := P.baseJoin H ess p
  onto := Function.surjective_id

/-- A map between the expanded CW stages that realizes the prescribed edge paths. -/
structure ExpandedMap (S : (P.expand H ess).Space.{u}) (T : (P.expandTarget H ess).Space.{u}) where
  /-- The continuous map between the expanded source and target. -/
  map : C(S.A.stage.carrier, T.A.stage.carrier)
  edge : ∀ a t, map (S.A.base ((P.expand H ess).walk S.G a t)).val =
    (T.A.base ((P.expandTarget H ess).walk T.G (m.expandLabel a) t)).val
  disk : ∀ j z, map (S.A.disks.chart j z) = T.A.disks.chart j.1 z

theorem expandedMap (S : (P.expand H ess).Space.{u}) (T : (P.expandTarget H ess).Space.{u}) :
    Nonempty (P.ExpandedMap H ess S T) := by
  obtain ⟨f, _, edge⟩ := m.expandedGraph H S.G T.G
  have walk (a : (Fin m.edges ⊕ Fin m.vertices) × Bool) (t : I) :
      f ((P.expand H ess).walk S.G a t) =
        (P.expandTarget H ess).walk T.G (m.expandLabel a) t := edge a t
  let l : C(S.A.disks.lower, T.A.stage.carrier) :=
    ⟨fun x => (T.A.base (f (S.A.base.symm x))).val, continuous_subtypeVal.comp
      (T.A.base.continuous.comp (f.continuous.comp S.A.base.symm.continuous))⟩
  have base (x : S.G.space) : l (S.A.base x) = (T.A.base (f x)).val := by
    change (T.A.base (f (S.A.base.symm (S.A.base x)))).val = _
    rw [S.A.base.symm_apply_apply]
  have bottom (j : Σ j : Fin m.faces, Fin (m.X.k j)) (s : I) :
      ∃ x : S.G.space, S.A.disks.chart j (Rose.square s 0) = (S.A.base x).val ∧
        T.A.disks.chart j.1 (Rose.square s 0) = (T.A.base (f x)).val := by
    obtain ⟨p, u, v, t, w, time⟩ := divide _ ((P.expand H ess).positions_ne j.1) _
      (mul_nonneg s.property.1 (Nat.cast_nonneg _)) (mul_le_of_le_one_left
          (Nat.cast_nonneg _) s.property.2)
    have own := ((P.expand H ess).cycle.mem j.1 p).mp (by simp [w])
    have read : m.expandLabel ((P.expand H ess).ends p j.2.val) =
        (P.expand H ess).start p :=
      (P.expand H ess).reads p j.2.val (by rw [own]; exact j.2.isLt)
    refine ⟨_, S.bottom j.1 j.2 p u v w t s time, ?_⟩
    rw [walk, read]
    exact T.bottom j.1 (0 : Fin 1) p u v w t s time
  have rim (j : Σ j : Fin m.faces, Fin (m.X.k j)) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      T.A.disks.chart j.1 z = l ⟨S.A.disks.chart j z, S.A.disks.boundary j z hz⟩ := by
    have agree : ∃ x : S.G.space, S.A.disks.chart j z = (S.A.base x).val ∧
        T.A.disks.chart j.1 z = (T.A.base (f x)).val := by
      rcases Rose.boundary_square z hz with h|h
      · rw [← Rose.square_uv z, h]
        exact bottom j _
      · rw [← Rose.square_uv z, S.sides _ _ _ h, T.sides _ _ _ h]
        exact bottom j 0
    obtain ⟨x, hx, hy⟩ := agree
    exact hy.trans ((base x).symm.trans (congrArg l (Subtype.ext hx.symm)))
  obtain ⟨g, hl, hd⟩ := Cells.glue S.A.disks l (fun j => T.A.disks.chart j.1) rim
  refine ⟨⟨g, ?_, hd⟩⟩
  intro a t
  rw [hl, base, walk]

end WhiteheadDirect.Model.Polygon
