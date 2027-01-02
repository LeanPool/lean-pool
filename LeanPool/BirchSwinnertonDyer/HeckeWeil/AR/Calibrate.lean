/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Arithmetic
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutLaw

/-! # Calibration of cut values -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

lemma BTCost.cut_value {X : Type*} [Flags X] [CutTheory X]
    {f : X → WithTop ℝ} (hf : BTCost f) (t : ℝ) :
    f (ind (cut (hn f) t)) = ↑(-pair (ind (cut (hn f) t)) (hn f) : ℝ) :=
  hf.isClosed_calibrated.mem_of_tendsto (tendsto_clip_cut _ _)
    (.of_forall fun _ => hf.calibrated_clip
      (hf.calibrated_shift (hf.calibrated_dil hf.calibrated_hn _) _) _ _)

end OAI.NumberTheory.HeckeWeil.AR
