/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Frame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.JointTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Push
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Joint.Theory

/-!
# Frame law

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}

omit [W.Scaled] [W.TorComplete] in
private theorem frame (h : k.Active L D) : k.Frame L D := by
  let v := W.vertex P (.slot L.B L.w)
  have vp := h.ready.pd
  have j := h.ready.jointLaw h.plays.apart
  have sub : L.fieldDom D ⊆ (L.v.joint (legs D)).dom := by
    rw [j.joint_pd.dom]
    exact dpHull_subset
  have ff : (L.fieldRF D).Fine :=
    ⟨j.joint_pd.toEx.over sub (tail_domain ..), j.joint_pd.toLinear.over sub,
      ⟨_, tail_self h.plays.field_dp⟩⟩
  obtain ⟨bf,prod⟩ := VMark.JointTheory.action ff
    (k.tests.fine h.plays.compatible.batch)
    (by rw [k.tests.supp h.plays.compatible.batch]; exact h.plays.fresh.disjoint)
  exact {
    vertical := ⟨vp.toEx.pushT v, vp.toLinear.pushT v, vp.supp, vp.dom⟩
    slot := j.slot_pd _ _
    joint := (j.slot_product _ _).toJoint
    field := ⟨ff.toEx.pushT v, ff.toLinear.pushT v, ff.nonempty⟩
    bench := ⟨bf.toEx.pushT v, bf.toLinear.pushT v, bf.nonempty⟩
    product := prod.push v W.NIncl (W.ob_vertex_star P _) (W.arr_vertex_star P _)
  }

instance frameLaw : FrameLaw where
  get := frame

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
