/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.JM.Capacitor
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Angle
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Calibrate
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof

/-!
# Capacity from AR
-/

public section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR

theorem supports_of_cost {X : Type*} [Flags X] [CutTheory X]
    {f : X → WithTop ℝ} (h : BTCost f) : Supports (fun x => f (ind x)) (hn f) where
  submod x y := by simp only [ind_inf, ind_sup]; exact h.submod ..
  support x := h.toConeCost.support _
  equal t := h.cut_value t

instance : Capacitor where
  bank A := {
    supports s w hw hw' z f := supports_of_cost ((A.arith.restrict hw hw').aug_bt ..)
    cap s w hw hw' z f c d hc _ hf := by
      simpa using
        (A.arith.restrict hw hw').hn_inCap (l := fun _ => 0) (u := c) s (fun v hv => (hc v hv).2) hf
    charge_eq v x z c hc hz := by
      rw [inf_comm]
      exact OrderedSolar.charge_ind ⟨A.arith.solar v, A.arith.mono v⟩ x hc hz
  }

end OAI.NumberTheory.HeckeWeil.JM
