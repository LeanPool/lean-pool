/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.HNState
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.SystemAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveGrade

/-!
# Assemble SysAPI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma sysResults : S.Results where
  arithmetic A := arithmetic S A
  hn_tensor := hn_tensor S
  hn_act := hn_act S
  val_emHN V := val_emHN S V
  hn_emit := hn_emit S
  good_mono := good_mono S
  aug_split_mono h h' := aug_split_mono S h h'

/-- SysAPI, including GradeAPI. -/
instance sysAPI : SysAPI where
  toGradeAPI := gradeAPI
  inst := sysResults

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
