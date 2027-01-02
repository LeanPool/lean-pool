/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Determinant
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveMap
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveSystem

/-!
# Assemble IntegralAPI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma objects (G : Geo s) [EA G] (f : Value A B) : ObjResults G f where
  ind_pullObj hf := ind_pullObj hf
  gap_pullObj hf := gap_pullObj hf
  len_pullObj hf := len_pullObj hf

lemma integral [S.FullEA] (f : Value A B) : S.IntegralResults f where
  include_spec hf v X t _ := specialization S hf v X t
  determinant hf X V t ht := determinant S hf X V t ht

/-- IntegralAPI, including SysAPI and MapAPI. -/
instance integralAPI : IntegralAPI where
  toMapAPI := mapAPI
  inst := sysResults
  obj G _ _ _ f := objects G f
  sys S _ _ _ f := integral S f

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
