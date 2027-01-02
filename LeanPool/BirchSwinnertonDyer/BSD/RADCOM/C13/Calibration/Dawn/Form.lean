/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.Dawn.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.PEC
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.JointTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.Dawn.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Joint.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.PEC.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Cal.Calibration

/-!
# Profile-event pixels on legal tails
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

public instance formTheory :
    FormTheory where
  form {b} x := by
    have law := (b.valid.pec b.good x.room).events x.valid x.signed
    have slot := (b.valid.toActions.jointLaw x.room.disjoint).slot_pd b.B b.w
    have h := law.pec x.ev_valid b.w
    have pixel : Pixel x.F x.X x.l x.r := {
      flat := h.flat
      left := (x.prefixes b.below).flat.over h.subset
      right := (x.prefixes b.le_top).flat.over h.subset
      left_meet := by rw [inf_comm]; exact (x.event b.below).flat_inf
      right_meet := by rw [inf_comm]; exact (x.event b.le_top).flat_inf
      le ha := b.profile.anti x.room b.B b.w b.le b.le_top (h.subset ha)
    }
    exact ⟨h.fine, slot.supp, x.dom, pixel, fun ha hc => law.dp x.ev_valid ha hc b.w⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
