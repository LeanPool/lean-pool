/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.MakeLens
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.MakeBatch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.CloseBatch
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Joint
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.OuterLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Close.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.FinalLens
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Projection
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.OuterProof

/-! Slot assembly: choose the joint system where the lens and
all finite programs are realized, then apply cursor closure. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

instance slotTheory :
    SlotTheory where
  provides := by
    intro W V _ _ _ _ _ Uj _ J _ δ _ _ G hG a r _ _ _ _ _
    obtain ⟨D, hd, ld, L, sL, lL⟩ := exists_joint_exp NW.ul V KB
    obtain ⟨o⟩ := OuterTheorem.exists_outer δ.toStrong L
    obtain ⟨N⟩ := (inferInstance : Nonempty (Rig δ.toStrong L r.Φ))
    obtain ⟨lens⟩ := MakeLens.make δ hG r o N
    exact CloseBatches.close lens.exterior (MakeBatch.make lens)

end OAI.NumberTheory.BSD.RADCOM.C10
